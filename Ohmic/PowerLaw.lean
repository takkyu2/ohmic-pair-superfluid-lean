module

public import Ohmic.Loss
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact primitives and inverse moments of the uncut Ohmic return amplitude. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

namespace Laplace

open Real

variable {b d s t x : ℝ}

def weight (b t : ℝ) := exp (-(b * log (1+t)))

def first (b t : ℝ) := weight (b-1) t / (b-1)

def second (b t : ℝ) := weight (b-2) t / (b-1) / (b-2)

def moment (b t : ℝ) := t * first b t + second b t

@[simp] theorem weight_zero (b : ℝ) : weight b 0 = 1 := by simp [weight]

theorem weight_pos (b t : ℝ) : 0 < weight b t := exp_pos _

theorem weight_eq (b : ℝ) (ht : 0 ≤ t) : weight b t = (1+t)^(-b) := by
  rw [Real.rpow_def_of_pos (by positivity),weight]
  congr 1; ring

theorem weight_step (b : ℝ) (ht : 0 ≤ t) :
    weight (b-1) t = (1+t) * weight b t := by
  unfold weight
  calc
    _ = exp (log (1+t)) * exp (-(b * log (1+t))) := by rw [← exp_add]; congr 1; ring
    _ = _ := by rw [exp_log (by positivity)]

theorem weight_anti (hb : 0 ≤ b) : AntitoneOn (weight b) (Ici 0) := by
  intro s hs t _ h
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (log_le_log (by linarith [mem_Ici.mp hs]) (by linarith)) hb))

theorem weight_le (hb : 0 ≤ b) (ht : 0 ≤ t) : weight b t ≤ 1 := by
  simpa using weight_anti hb (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht) ht

theorem weight_deriv (b : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (weight b) (-(b * weight (b+1) t)) t := by
  have he := weight_step (b+1) ht
  rw [add_sub_cancel_right] at he
  convert ((log_deriv ht).const_mul b).neg.exp using 1
  · rfl
  change -(b * weight (b+1) t) = weight b t * _
  rw [he]
  field_simp

theorem first_deriv (hb : 1 < b) (ht : 0 ≤ t) :
    HasDerivAt (first b) (-(weight b t)) t := by
  have h := (weight_deriv (b-1) ht).div_const (b-1)
  rw [sub_add_cancel,neg_div,mul_div_cancel_left₀ _ (sub_pos.mpr hb).ne'] at h
  exact h

theorem second_deriv (hb : 2 < b) (ht : 0 ≤ t) :
    HasDerivAt (second b) (-first b t) t := by
  convert ((weight_deriv (b-2) ht).div_const (b-1)).div_const (b-2) using 1
  · rfl
  rw [show b - 2 + 1 = b - 1 by ring,first]
  have h : 0 < b-1 := by linarith
  have h' := sub_pos.mpr hb
  field_simp

theorem moment_deriv (hb : 2 < b) (ht : 0 ≤ t) :
    HasDerivAt (moment b) (-(t * weight b t)) t := by
  convert ((hasDerivAt_id' t).mul (first_deriv (by linarith : 1 < b) ht)).add
    (second_deriv hb ht) using 1
  · rfl
  ring

theorem first_pos (hb : 1 < b) (t : ℝ) : 0 < first b t :=
  div_pos (weight_pos ..) (sub_pos.mpr hb)

theorem second_pos (hb : 2 < b) (t : ℝ) : 0 < second b t :=
  div_pos (div_pos (weight_pos ..) (by linarith)) (by linarith)

theorem first_vanish (hb : 1 < b) : Tendsto (first b) atTop (𝓝 0) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop
    tendsto_id (C := (1:ℝ)))
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop (sub_pos.mpr hb))
  simpa [first,weight,Function.comp_def] using! he.div_const (b-1)

theorem weight_cont (b : ℝ) : ContinuousOn (weight b) (Ici 0) :=
  fun _ ht => (weight_deriv b ht).continuousAt.continuousWithinAt

theorem first_cont (b : ℝ) : ContinuousOn (first b) (Ici 0) :=
  (weight_cont _).div_const _

theorem weight_integral (hb : 1 < b) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, weight b s) = 1/(b-1) - first b t := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := first b) (f' := fun s => -weight b s)
    (fun _ hs => first_deriv hb (mem_Icc.mp (uIcc_of_le ht ▸ hs)).1)
    ((weight_cont b).neg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
      |>.intervalIntegrable)
  rw [intervalIntegral.integral_neg] at he
  have h0 : first b 0 = 1/(b-1) := by simp [first]
  linarith

end Laplace

end Fock
end Ohmic
