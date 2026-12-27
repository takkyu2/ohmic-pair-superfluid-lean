module

public import Ohmic.Estimate

/-! Lower form bound for the continuum reservoir and a configuration graph. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V] (D : Band (medium V p))
    {η : ℝ}

def highField (T : Net V C) (D : Band (medium V p)) (v : C → Packet V p) :=
  ∑ i, br (D.highE (charge (T.r i))) (v i) (v i)

def virtual (T : Net V C) (D : Band (medium V p)) (η a₂ a₁ : ℝ) (v : C → Packet V p) :=
  a₂ * T.back v +
    η * q p D.d * a₁ * ∑ j, T.other j * br innerK (v j) (v j)

def spare (K t d : ℝ) := 1-t*K/d

def reduced (T : Net V C) (D : Band (medium V p)) (η K t U a₂ a₁ : ℝ) (v : C → Packet V p) :=
  U * T.penalty v - t*q p D.d*K*size v - t^2 / spare K t D.d * T.virtual D η a₂ a₁ v

theorem spare_pos {d t : ℝ} (hd : 0 < d) (ht : t*K < d) : 0 < spare K t d :=
  sub_pos.mpr ((div_lt_one hd).mpr ht)

theorem gap_sum (T : Net V C) (v : C → Packet V p) :
    D.d * size (T.Q D v) ≤ T.highField D v := by
  rw [size,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => D.gap (charge (T.r i)) _

theorem high_budget (h : T.Regular K) {t : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (v : C → Packet V p) :
    t * T.kinetic (T.Q D v) (T.Q D v) + spare K t D.d * T.highField D v ≤
      T.fieldEnergy v := by
  have hg : size (T.Q D v) ≤ T.highField D v / D.d := by
    rw [le_div_iff₀ D.pos,mul_comm]
    exact gap_sum D T v
  have he : T.highField D v ≤ T.fieldEnergy v :=
    Finset.sum_le_sum fun i _ => D.energy_le (charge (T.r i)) _
  have hk := mul_le_mul_of_nonneg_left ((h.kin_le (T.Q D v)).trans
    (mul_le_mul_of_nonneg_left hg hK)) ht
  unfold spare
  simp only [div_eq_mul_inv] at hk ⊢
  linarith only [hk,he]

variable {a₂ a₁ : ℝ}

theorem inverse_sum (hp : 1 < p) (h : T.Regular K) (hη : 1 ≤ η) (hc : T.Compatible η)
    (h₂ : inverseMoment (2*p) D.d ≤ a₂) (h₁ : inverseMoment p D.d ≤ a₁)
    (t : ℝ) {a : ℝ} (ha : 0 < a) (v : C → Packet V p) :
    2*t*(∑ i, br innerK (T.Q D v i) (T.fromNbr (T.P D v) i)) ≤
    a * T.highField D v + t^2/a * T.virtual D η a₂ a₁ (T.lowPackets D v) := by
  rw [virtual, ← loss_total, show T.back (T.lowPackets D v) =
    ∑ i, T.diagonalReturn i (T.lowPackets D v) from rfl]
  simp only [highField,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    D.inverse_scaled _ (v i) _ ha t (row_integral D hp h hη hc h₂ h₁ v i)

theorem reduce (hp : 1 < p) (h : T.Regular K) (hη : 1 ≤ η) (hc : T.Compatible η)
    (h₂ : inverseMoment (2*p) D.d ≤ a₂) (h₁ : inverseMoment p D.d ≤ a₁)
    {t U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U) (hK : 0 ≤ K) (hd : t*K < D.d)
    (v : C → Packet V p) :
    T.reduced D η K t U a₂ a₁ (T.lowPackets D v) ≤ T.energy t U v := by
  have hm := inverse_sum D hp h hη hc h₂ h₁ t (spare_pos D.pos hd) v
  have hb := high_budget D h ht hK v
  have hl := mul_le_mul_of_nonneg_left (h.kin_le (T.lowPackets D v))
    (mul_nonneg ht (q_pos p D.d).le)
  have hz := mul_nonneg hu (h.penalty_nn (T.Q D v))
  rw [energy,kin_split D (by linarith) h,penalty_split D]
  unfold reduced
  linarith only [hm,hb,hl,hz]

theorem reduced_lower [Nonempty C] (hp : 1 < p) (h : T.Regular K) (hη : 1 ≤ η)
    (hc : T.Compatible η)
    (h₂ : inverseMoment (2*p) D.d ≤ a₂) (h₁ : inverseMoment p D.d ≤ a₁)
    {t U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U) (hK : 0 ≤ K)
    (hd : t*K < D.d) {e : ℝ} (he : e ≤ 0)
    (hr : ∀ v : C → Packet V p, e * size v ≤ T.reduced D η K t U a₂ a₁ v) :
    e ≤ T.bottom p t U := by
  refine T.bottom_ge fun v => le_trans ?_ (reduce D hp h hη hc h₂ h₁ ht hu hK hd v)
  rw [size_split (T := T) D]
  exact le_trans (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (size_nn _)) he) (hr _)

theorem sharp_nn (hp : 1 < p) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ sharp (2*p) d := by
  have h1 : 0 < 2*p-1 := by linarith
  have h2 : 0 < 2*p-2 := by linarith
  have h3 : 0 < p := by linarith
  unfold sharp
  positivity

theorem crude_nn (hp : 1 < p) : 0 ≤ crude p := by
  unfold crude
  exact div_nonneg (by linarith) (by linarith)

def lowerRow (T : Net V C) (p t U K η d a₂ a₁ : ℝ) (j : C) :=
  U*T.D j - t*q p d*K - t^2 / spare K t d *
    (a₂ * T.count j + η*q p d*a₁ * T.other j)

theorem row_lower [Nonempty C] (hp : 1 < p) (h : T.Regular K) (hη : 1 ≤ η)
    (hc : T.Compatible η)
    (h₂ : inverseMoment (2*p) D.d ≤ a₂) (h₁ : inverseMoment p D.d ≤ a₁)
    {t U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U) (hK : 0 ≤ K)
    (hd : t*K < D.d) {e : ℝ} (he : e ≤ 0)
    (hr : ∀ j, e ≤ T.lowerRow p t U K η D.d a₂ a₁ j) :
    e ≤ T.bottom p t U := by
  apply reduced_lower D hp h hη hc h₂ h₁ ht hu hK hd he
  intro v
  have ha := spare_pos D.pos hd
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.back_rows v) ((moment_nn (by linarith) D.pos).trans h₂))
      (show 0 ≤ t^2 / spare K t D.d by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_right (hr j) ((psd_inner _).nn (v j))
  unfold lowerRow at hsum
  simp only [sub_mul, add_mul, mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  unfold reduced virtual penalty size
  linarith only [hm,hsum]

end Net

end Fock
end Ohmic
