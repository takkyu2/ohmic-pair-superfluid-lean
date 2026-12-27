module

public import Ohmic.HotCost

/-! A static partition lower bound including all allowed occupations. The constants do not grow with the cap. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} [NeZero B] {d : Well} {E : Type} [Fintype E]

open Well

def refSite (d : Well) (B n : ℕ) [NeZero B] :=
  (∑ m ∈ Well.space (d.ν+1), d.diagonal (B:=B) (n:=n) (d.number 0 m)) / denom d.γ ^ 2

theorem ref_pos (h : d.Proper) : 0 < refSite d B n :=
  div_pos (sum_pos (fun _ _ => diagonal_pos ..) ⟨(0,0),by simp [Well.space]⟩)
    (pow_pos (denom_pos h.warm) _)

omit [Fintype E] in
theorem static_weight (s : Finset E) {m : Minima} (hm : m ∈ Well.space (d.ν+1)) :
    d.localWeight s (fun _ => off B n) (d.number 0 m) =
      d.diagonal (B:=B) (n:=n) (d.number 0 m) := by
  rw [localWeight,ite_eq_left (fits hm)]
  simp [Well.internal,Well.leg,off,Well.oneStep,Well.sourceFactor,Well.seam,static]

omit [Fintype E] in
theorem static_site (s : Finset E) :
    d.siteSum s (fun _ => off B n) 0 = refSite d B n :=
  congrArg (· / denom d.γ ^ 2) (sum_congr rfl (fun _ hm => static_weight s hm))

omit [Fintype E] in
theorem site_bound (h : d.Proper) (hw : 3*d.γ ≤ 1)
    (s : Finset E) (x : E → Stream B n) (g : Numbers B n) :
    d.siteSum s x g ≤ 4 * refSite d B n := by
  rw [siteSum,refSite,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun m hm => (local_estimate h s x g m).2.trans ?_
  exact (under (B:=B) (n:=n) h hm).trans (mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr hw).trans (Real.exp_one_lt_three.le.trans (by norm_num)))
      (diagonal_pos ..).le)

end Ohmic.Phase.Clock.Dyson.Hot
