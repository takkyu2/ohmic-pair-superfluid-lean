module

public import Ohmic.Scalars
public import Ohmic.Pair

/-! Finite-hopping two-particle binding and the uniform small-hopping limit. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

namespace Fock

open Classical

open Net Laplace

variable {V : Type} [Fintype V] {J : V → V → ℝ} {z p t u : ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V]

def binding (J : V → V → ℝ) (p t U : ℝ) :=
  2 * (oneNet J).bottom p t 0 - (pairNet J).bottom p t U

def residue (z p t : ℝ) := 1 + t^2 * J0 (2*p) * (4*z)

def singleAt (z p t d w a₂ a₁ : ℝ) :=
  z*(2*p-1)*(w/t + (a₂ + (z-1)*w*a₁)/spare z t d)

def singleBound (z p t d w : ℝ) :=
  singleAt z p t d w (sharp (2*p) d) (crude p)

def certificate (z p t u d w : ℝ) :=
  (4*z-u)/residue z p t - 2*singleBound z p t d w

def bindingError (p z u t : ℝ) :=
  2*modulus p z 0 1 0 t + modulus p (2*z) 1 2 u t

theorem binding_limit (hp : 1 < p) (z u : ℝ) :
    Tendsto (bindingError p z u) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mul_zero,zero_add] using!
    ((modulus_limit hp z 0 1 0).const_mul 2).add (modulus_limit hp (2*z) 1 2 u)

theorem binding_uniform (hp : 1 < p) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (V : Type) [Fintype V] [Nontrivial V] [MeasurableSpace V]
      [MeasurableSingletonClass V] (J : V → V → ℝ), Lattice J z →
      |binding J p t (u*A p t)/A p t - max (2*z-u) 0| ≤ bindingError p z u t := by
  filter_upwards [Net.uniform hp (le_refl (0:ℝ)) hz (le_refl (0:ℝ)) le_rfl,
    Net.uniform hp hu (by positivity : 0 ≤ 2*z) (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (1:ℝ) ≤ 2)] with t h1 h2
  intro V _ _ _ _ J h
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have ha := h1 V V (oneNet J) h.single_regular h.single_compatible (fun _ => le_rfl) ⟨i,rfl⟩
  have hb := h2 V (V × V) (pairNet J) h.pair_regular h.pair_compatible (max_site J) (other_site J)
  rw [zero_mul,h.single_edge le_rfl,abs_le] at ha
  rw [h.pair_edge hu,abs_le] at hb
  rw [binding,bindingError,abs_le]
  simp only [sub_div, mul_div_assoc] at *
  rcases le_total u (2*z) with h'|h'
  · rw [max_eq_left (by linarith)]
    rw [min_eq_left (by linarith)] at hb
    constructor <;> linarith
  · rw [max_eq_right (by linarith)]
    rw [min_eq_right (by linarith)] at hb
    constructor <;> linarith

namespace Lattice

variable [Nonempty V] (h : Lattice J z)

include h

theorem onsite_trial (hp : 1 < p) (ht : 0 ≤ t) (hu : 0 ≤ u) (hz : ∃ i, (pairNet J).D i = 0) :
    (pairNet J).bottom p t (u*A p t) * residue z p t ≤ (u-4*z)*A p t := by
  have he := Net.upper_block h.pair_regular hp ht (mul_nonneg hu (A_nn hp t)) hz
    site_block site_nn (by rw [site_unit]; positivity)
  rw [site_unit,site_cost,h.site_hop,h.next_cost] at he
  unfold residue
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card V : ℝ) by positivity)
  linarith only [he]

theorem one_lower (hp : 1 < p) (ht : 0 < t) {d : ℝ} (hd : 0 < d) (hs : t*z < d)
    {w : ℝ} (hw : q p d ≤ w) (hz : 1 ≤ z)
    {a₂ a₁ : ℝ} (h₂ : inverseMoment (2*p) d ≤ a₂) (h₁ : inverseMoment p d ≤ a₁) :
    -(singleAt z p t d w a₂ a₁ * A p t) ≤ (oneNet J).bottom p t 0 := by
  have hz0 := h.degree_nn
  have hq := q_pos p d
  have hsp := spare_pos hd hs
  have ha := A_pos hp ht
  have hf := (moment_nn (by linarith) hd).trans h₂
  have hc := (moment_nn hp hd).trans h₁
  have hz1 := sub_nonneg.mpr hz
  have hp1 : 0 < 2*p-1 := by linarith
  have hw' := hq.trans_le hw
  apply Net.row_lower (T := oneNet J) ⟨d,hd⟩ hp h.single_regular le_rfl
    h.single_compatible h₂ h₁ ht.le le_rfl hz0 hs
  · unfold singleAt
    exact neg_nonpos.mpr (by positivity)
  intro i
  simp only [lowerRow,h.single_count,h.single_other,zero_mul,one_mul]
  have h1 := mul_le_mul_of_nonneg_left hw (mul_nonneg ht.le hz0)
  have h2 := mul_le_mul_of_nonneg_left hw (mul_nonneg
    (div_nonneg (sq_nonneg t) hsp.le) (mul_nonneg (mul_nonneg hz0 hz1) hc))
  have he : singleAt z p t d w a₂ a₁ * A p t = t*z*w + t^2 / spare z t d *
      (a₂ * z + w * a₁ * (z*(z-1))) := by
    unfold singleAt A
    field_simp
  rw [he]
  linarith only [h1,h2]

theorem certified_of [Nontrivial V] (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u)
    {d : ℝ} (hd : 0 < d) (hs : t*z < d) {w : ℝ} (hw : q p d ≤ w) (hz : 1 ≤ z)
    {a₂ a₁ : ℝ} (h₂ : inverseMoment (2*p) d ≤ a₂) (h₁ : inverseMoment p d ≤ a₁) :
    (4*z-u)/residue z p t - 2*singleAt z p t d w a₂ a₁ ≤ binding J p t (u*A p t)/A p t := by
  have h1 := h.one_lower hp ht hd hs hw hz h₂ h₁
  have h2 := h.onsite_trial hp ht.le hu (other_site J)
  have hr : 0 < residue z p t := by
    have h3 := J0_pos hp
    have h4 := h.degree_nn
    unfold residue
    positivity
  rw [binding,le_div_iff₀ (A_pos hp ht)]
  have he : (4*z-u)/residue z p t * A p t ≤ -(pairNet J).bottom p t (u*A p t) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith
  linarith

theorem certified [Nontrivial V] (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u)
    {d : ℝ} (hd : 0 < d) (hs : t*z < d) {w : ℝ} (hw : q p d ≤ w) (hz : 1 ≤ z) :
    certificate z p t u d w ≤ binding J p t (u*A p t)/A p t := by
  exact h.certified_of hp ht hu hd hs hw hz (moment_fine (by linarith) hd) (moment_coarse hp hd)

theorem certified_exact [Nontrivial V] (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u)
    {d : ℝ} (hd : 0 < d) (hs : t*z < d) (hz : 1 ≤ z) :
    (4*z-u)/(1 + 4*z*t^2/((2*p-1)*(2*p-2))) - 2*z*(2*p-1)*
      (q p d/t + (inverseMoment (2*p) d + (z-1)*q p d*inverseMoment p d)/(1-z*t/d))
        ≤ binding J p t (u*A p t)/A p t := by
  have g := h.certified_of hp ht hu hd hs le_rfl hz le_rfl le_rfl
  unfold residue J0 singleAt spare at g
  apply le_trans (le_of_eq ?_) g
  ring

end Lattice

end Fock
end Ohmic
