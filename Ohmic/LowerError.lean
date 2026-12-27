module

public import Ohmic.Effective

/-! Volume-independent error on the lower side of the effective energy. -/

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

def prefactor (p K t d : ℝ) := (2*p-1)/spare K t d

def leftError (p K η t d : ℝ) :=
  (2*p-1)*(q p d/t)*K + (prefactor p K t d * sharp (2*p) d - 1)*K^2 +
    prefactor p K t d * (η*q p d*crude p) * K^2

theorem prefactor_le {d t : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hd : 0 < d) (hs : t*K < d) :
    0 ≤ prefactor p K t d ∧ 1 ≤ prefactor p K t d * sharp (2*p) d := by
  have ha := spare_pos hd hs
  have hb : 0 < 2*p-1 := by linarith
  have hc : 0 < 2*p-2 := by linarith
  have hp0 : 0 < p := by linarith
  have h0 : 0 < prefactor p K t d := div_pos hb ha
  have hl : 2*p-1 ≤ prefactor p K t d :=
    le_div_iff₀ ha |>.mpr (mul_le_of_le_one_right hb.le
      (sub_le_self _ (div_nonneg (mul_nonneg ht hK) hd.le)))
  refine ⟨h0.le, ?_⟩
  unfold sharp
  rw [mul_add]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg h0.le (by positivity)))
  rw [← mul_div_assoc,mul_one]
  exact (one_le_div hb).mpr hl

theorem left_nn {d t : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hη : 1 ≤ η) (hd : 0 < d) (hs : t*K < d) : 0 ≤ leftError p K η t d := by
  obtain ⟨ha,hb⟩ := prefactor_le hp hK ht hd hs
  have hq := q_pos p d
  have he : 0 < η := by linarith
  have hc := crude_nn hp
  have h0 : 0 < 2*p-1 := by linarith
  have h1 := sub_nonneg.mpr hb
  unfold leftError
  positivity

theorem master_lower [Nonempty C] (hp : 1 < p) (h : T.Regular K) (hη : 1 ≤ η)
    (hc : T.Compatible η) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hd : t*K < D.d) (hz : ∃ j, T.D j = 0) :
    T.effectiveEdge u - leftError p K η t D.d ≤ T.bottom p t (u*A p t)/A p t := by
  have ha := A_pos hp ht
  have hl := left_nn hp hK ht.le hη D.pos hd
  have hz' := effective_nonpos h hu hz
  rw [le_div_iff₀ ha]
  apply reduced_lower D hp h hη hc (moment_fine (by linarith) D.pos) (moment_coarse hp D.pos)
    ht.le (mul_nonneg hu ha.le) hK hd
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
  intro v
  have h1 := lift_scalar v (effective_le h hu)
  have ho : (∑ j, T.other j * br innerK (v j) (v j)) ≤ K^2 * size v := by
    rw [size,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.other_le j)
      ((psd_inner _).nn _)
  obtain ⟨hf,hr⟩ := prefactor_le hp hK ht.le D.pos hd
  have h2 := mul_le_mul_of_nonneg_left (h.back_le v) (sub_nonneg.mpr hr)
  have h3 := mul_le_mul_of_nonneg_left ho (mul_nonneg hf (mul_nonneg
    (mul_nonneg (by linarith : 0 ≤ η) (q_pos p D.d).le) (crude_nn hp)))
  have he : t^2 / spare K t D.d = A p t * prefactor p K t D.d := by
    unfold A prefactor
    have hp' : 0 < 2*p-1 := by linarith
    have hsp := spare_pos D.pos hd
    field_simp
  have hh : t * q p D.d * K = A p t * ((2*p-1)*(q p D.d/t)*K) := by
    unfold A
    have hp' : 0 < 2*p-1 := by linarith
    field_simp
  rw [reduced,virtual,he,hh,leftError]
  linarith only [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 ha.le,
    mul_le_mul_of_nonneg_left h3 ha.le]

end Net

end Fock
end Ohmic
