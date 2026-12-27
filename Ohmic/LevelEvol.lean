module

public import Ohmic.Oscillator
public import Ohmic.Bounded
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Evolution on the unit interval for bounded measurable driving. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

section
@[local instance 2100] theorem clockAction : ContinuousSMul ℝ ℝ :=
  IsModuleTopology.toContinuousSMul ℝ ℝ
/-- An absolutely continuous function and its almost everywhere derivative. -/
def Evol (f g : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 1 ∧ ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) 1 → HasDerivAt f (g t) t
end

namespace Evol

variable {f g h k : ℝ → ℝ}

theorem continuous (hf : Evol f g) : ContinuousOn f (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using hf.1.continuousOn

theorem const (c : ℝ) : Evol (fun _ => c) (fun _ => 0) :=
  ⟨contDiff_const.contDiffOn.absolutelyContinuousOnInterval,
    .of_forall fun t _ => hasDerivAt_const t c⟩

theorem identity : Evol (fun x => x) (fun _ => 1) :=
  ⟨contDiff_id.contDiffOn.absolutelyContinuousOnInterval,
    .of_forall fun t _ => hasDerivAt_id' t⟩

theorem change (hf : Evol f g) (he : ∀ t ∈ Icc (0:ℝ) 1, g t = k t) : Evol f k := by
  refine ⟨hf.1,?_⟩
  filter_upwards [hf.2] with t ht h
  rw [← he t h]
  exact ht h

theorem add (hf : Evol f g) (hh : Evol h k) :
    Evol (fun t => f t + h t) (fun t => g t + k t) := by
  refine ⟨hf.1.fun_add hh.1,?_⟩
  filter_upwards [hf.2,hh.2] with t ht hu h
  exact (ht h).add (hu h)

theorem sub (hf : Evol f g) (hh : Evol h k) :
    Evol (fun t => f t - h t) (fun t => g t - k t) := by
  refine ⟨hf.1.fun_sub hh.1,?_⟩
  filter_upwards [hf.2,hh.2] with t ht hu h
  exact (ht h).sub (hu h)

theorem mul (hf : Evol f g) (hh : Evol h k) :
    Evol (fun t => f t * h t) (fun t => g t * h t + f t * k t) := by
  refine ⟨hf.1.fun_mul hh.1,?_⟩
  filter_upwards [hf.2,hh.2] with t ht hu h
  exact (ht h).mul (hu h)

theorem scale (hf : Evol f g) (c : ℝ) :
    Evol (fun t => c * f t) (fun t => c * g t) := by
  refine ⟨hf.1.const_mul c,?_⟩
  filter_upwards [hf.2] with t ht h
  exact (ht h).const_mul c

theorem integral (hf : IntervalIntegrable f volume 0 1) :
    Evol (fun t => ∫ s in (0:ℝ)..t, f s) f := by
  have h : (0:ℝ) ∈ uIcc (0:ℝ) 1 := left_mem_uIcc
  refine ⟨hf.absolutelyContinuousOnInterval_intervalIntegral h,?_⟩
  filter_upwards [hf.ae_hasDerivAt_integral] with t ht hu
  exact ht (by simpa only [uIcc_of_le zero_le_one] using hu) 0 h

theorem exponential (hf : Evol f g) :
    Evol (fun t => Real.exp (f t)) (fun t => Real.exp (f t) * g t) := by
  refine ⟨?_,?_⟩
  · have hs := isCompact_uIcc.image_of_continuousOn hf.1.continuousOn
    obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0:ℝ)
    obtain ⟨L,hL⟩ := Real.contDiff_exp.contDiffOn.exists_lipschitzOnWith (n:=1) one_ne_zero
      (convex_closedBall 0 R) (isCompact_closedBall 0 R)
    exact hL.comp_absolutelyContinuousOnInterval (fun x hx => hR ⟨x,hx,rfl⟩) hf.1
  filter_upwards [hf.2] with t ht hu
  exact (ht hu).exp

end Evol

end Ohmic.Level
