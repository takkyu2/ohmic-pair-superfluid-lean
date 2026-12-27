module

public import Ohmic.Window

/-! Only a one-star test remains after the Ohmic local estimates. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {V E Ω : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {p g : Ω → ℝ} {S : Finset V} {H : E → Finset V}

def normalizer (p g : Ω → ℝ) := ∑ z, p z * g z ^ 2

def scaleDens (p g : Ω → ℝ) (s : Finset E) (i : E) (z : Ω) :=
  density p i z / if i ∈ s then 1 else normalizer p g

omit [Fintype E] [Nonempty Ω] in
theorem scaled (hp : ∀ y, 0 ≤ p y) (hg : 1 ≤ normalizer p g)
    (s : Finset E) (i : E) (z : Ω) :
    0 ≤ scaleDens p g s i z ∧ scaleDens p g s i z ≤ density p i z := by
  have hd : 0 ≤ density p i z := mul_nonneg (by positivity) (hp z)
  have hh : (1:ℝ) ≤ if i ∈ s then 1 else normalizer p g := by split <;> trivial
  exact ⟨div_nonneg hd (zero_le_one.trans hh),div_le_self hd hh⟩

omit [Fintype E] in
theorem unit_edge (hg : 1 ≤ normalizer p g) {s : Finset E} {i : E} (hi : i ∉ s) :
    mean (fun z => scaleDens p g s i z * g z ^ 2) = 1 := by
  have hn : normalizer p g ≠ 0 := by linarith
  have hm : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean,scaleDens,ite_eq_right hi,density,div_mul_eq_mul_div,mul_assoc,← sum_div,← mul_sum]
  change _ * (↑(Fintype.card Ω) * normalizer p g / normalizer p g) = _
  rw [mul_div_cancel_right₀ _ hn,inv_mul_cancel₀ hm]

theorem off (hg : 1 ≤ normalizer p g) {v : V} (hv : v ∉ halo H S) :
    mean (fun x => dens (scaleDens p g (touching H S)) (Thin.incident H v) x *
      (∏ e ∈ Thin.incident H v, g (x e)) ^ 2) = 1 := by
  let ρ := scaleDens p g (touching H S)
  let f (i : E) (z : Ω) := ρ i z * g z ^ 2
  have h (e : E) (he : e ∈ Thin.incident H v) : e ∉ touching H S := by
    intro h'
    obtain ⟨w,hw,h₁⟩ := mem_biUnion.mp h'
    exact hv (mem_biUnion.mpr ⟨w,hw,side (mem_filter.mp h₁).2 (mem_filter.mp he).2⟩)
  have h₁ : mean (dens f (Thin.incident H v)) = 1 := by
    rw [mean_dens]
    exact prod_eq_one fun e he => unit_edge hg (h e he)
  unfold Tensor.dens at h₁ ⊢
  simpa only [f,ρ,prod_mul_distrib,prod_pow] using h₁

omit [DecidableEq V] [Nonempty Ω] in
theorem local_test {s : Finset E} {ρ : E → Ω → ℝ} {f u : (E → Ω) → ℝ}
    {q : (E → Ω) → Prop} {δ : ℝ} (hρ : ∀ i y, 0 ≤ ρ i y) (hu : Uses s u)
    (h : ∀ y, f y * bit (¬q y) ≤ u y)
    (hl : mean (fun y => dens ρ s y * u y) ≤ δ) (x : E → Ω) :
    smooth s (fun y => dens ρ s y * f y * bit (¬q y)) x ≤ δ := by
  have hx : Uses s (fun y => dens ρ s y * u y) :=
    fun y z he => congrArg₂ (· * ·) (dens_uses ρ _ y z he) (hu y z he)
  rw [← smooth_const hx (Subset.refl _) x] at hl
  refine le_trans (smooth_mono s ?_ x) hl
  intro y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (dens_nn hρ s y)

variable [Fintype V] {A : E → V → ℤ} {b n K : ℕ} {w T J r δ : ℝ}
    {π : Ω → Stream (bins b) n} {t : Time (bins b) n → ℝ}
    {F U : V → (E → Ω) → ℝ}

/-- The remaining smallness test looks at six independent edges only. -/
theorem joint_thermal (h : Warm b n J T w t) (ha : Linked H A) (hc : ∀ e, (H e).card = 2)
    (ht : NoTriangle H) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (hp : ∀ y, 0 ≤ p y) (hg : 1 ≤ normalizer p g)
    (hπ : ∀ y, ∑ z, p z * bit (π z = y) = weight (strength b) J y)
    (hn : ∀ i x, 0 ≤ F i x) (hf : ∀ i, Uses (Thin.incident H i) (F i))
    (hb : ∀ i x, F i x ≤ bath A w (strength b) t i (π ∘ x))
    (hd : ∀ i ∉ S, ∀ x, F i x = ∏ e ∈ Thin.incident H i, g (x e))
    (hr : 0 < r) (hr' : r ≤ 1) (hδ : 0 ≤ δ) (hs : δ ≤ tiny (envelope T) r)
    (hk : spill T b K ≤ δ)
    (hu : ∀ i ∈ S, Uses (Thin.incident H i) (U i))
    (hx : ∀ i ∈ S, ∀ x, F i x * bit (¬rare H A π K (ball H i) x) ≤ U i x)
    (hl : ∀ i ∈ S, mean (fun x => dens (density p) (Thin.incident H i) x * U i x) ≤ δ) :
    mean (fun x => dens (scaleDens p g (touching H S)) univ x * ∏ i, F i x) ≤ r ^ S.card := by
  let _ : NeZero b := ⟨h.scale.pos.ne'⟩
  let ρ := scaleDens p g (touching H S)
  have hρ : ∀ i y, 0 ≤ ρ i y := fun i y => (scaled hp hg _ i y).1
  have hρ' : ∀ i y, ρ i y ≤ density p i y := fun i y => (scaled hp hg _ i y).2
  have h7 := ball_card (fun e => (hc e).le) hz
  have he : 1 ≤ envelope T := Real.one_le_exp (by positivity)
  refine simultaneous (S:=S) (P:=fun i x => bath A w (strength b) t i (π ∘ x))
    hc ht hz hρ hn hb (fun i x => bath_le h.low h.high h.time A i _) hf hr hr' he hδ hs
    ?_ ?_ (fun v _ => region_mass h ha hz _ (h7 v) hπ hρ hρ')
    (fun v => rare H A π K (ball H v)) ?_
    (fun v _ => (region_rare h ha hz _ (h7 v) hπ hρ hρ' K).trans hk)
  · intro i hi
    have hi' := mt (fun h => self_halo h) hi
    simp only [hd i hi']
    exact (off hg hi).le
  · intro i
    simpa only [ρ,touching,singleton_biUnion,prod_singleton] using
      region_mass h ha hz {i} (by simp) hπ hρ hρ'
  intro i hi x
  refine local_test hρ (hu i hi) (hx i hi) ?_ x
  have he' (y : E → Ω) : dens ρ (Thin.incident H i) y = dens (density p) (Thin.incident H i) y :=
    prod_congr rfl fun e he => by simp [ρ,scaleDens,show e ∈ touching H S from
      mem_biUnion.mpr ⟨i,hi,he⟩]
  simpa only [he'] using hl i hi

end Clock

end Phase
end Ohmic
