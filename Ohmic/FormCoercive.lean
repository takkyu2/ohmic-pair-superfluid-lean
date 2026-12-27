module

public import Ohmic.FormResolvent
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Uniform coercivity of the resolvent equation below the edge. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Ohmic.Fock.Friedrichs

open Classical

open scoped InnerProductSpace
open ContinuousLinearMap

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable (J : F →L[ℝ] Y)

theorem shifted_equiv (hc : ∀ x, ‖J x‖ ≤ ‖x‖) {c : ℝ} (h : c < 1) :
    ∃ S : Y ≃L[ℝ] Y, ∀ y, S y = y - c • R J y := by
  let S := ContinuousLinearMap.id ℝ Y - c • R J
  let B : Y →L[ℝ] Y →L[ℝ] ℝ := (innerSL ℝ).comp S
  have hb : IsCoercive B := by
    refine ⟨1 - max 0 c,sub_pos.mpr (max_lt zero_lt_one h),fun y => ?_⟩
    change _ ≤ ⟪y - c • R J y,y⟫_ℝ
    rw [inner_sub_left,real_inner_smul_left,R_sq,real_inner_self_eq_norm_sq]
    have hh : c * ‖adjoint J y‖^2 ≤ max 0 c * ‖y‖^2 :=
      mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (norm_nonneg _) (adjoint_bound J hc y) _)
        (sq_nonneg _) (le_max_left ..)
    linarith only [hh]
  exact ⟨hb.continuousLinearEquivOfBilin,fun y =>
    ext_inner_right ℝ fun z => hb.continuousLinearEquivOfBilin_apply y z⟩

theorem residual (hc : ∀ x, ‖J x‖ ≤ ‖x‖) (x : F) :
    ‖J x - R J (J x)‖^2 ≤ ‖x‖^2 - ‖J x‖^2 := by
  change ‖J x - J (adjoint J (J x))‖^2 ≤ _
  rw [← map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hc _) 2).trans ?_
  rw [norm_sub_sq_real,adjoint_inner_right,real_inner_self_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (adjoint_bound J hc (J x)) 2]

end Ohmic.Fock.Friedrichs
