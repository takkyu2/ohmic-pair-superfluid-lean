module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The inverse at a point one unit below the variational edge. -/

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

def R : Y →L[ℝ] Y := J.comp (adjoint J)

theorem adjoint_bound (hc : ∀ x, ‖J x‖ ≤ ‖x‖) (y : Y) :
    ‖adjoint J y‖ ≤ ‖y‖ := by
  have h : ‖adjoint J‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact opNorm_le_bound J zero_le_one fun x => by simpa only [one_mul] using hc x
  simpa only [one_mul] using ((adjoint J).le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))

theorem R_inner (y z : Y) : ⟪R J y,z⟫_ℝ = ⟪adjoint J y,adjoint J z⟫_ℝ :=
  (adjoint_inner_right J (adjoint J y) z).symm

theorem R_sym (y z : Y) : ⟪R J y,z⟫_ℝ = ⟪y,R J z⟫_ℝ :=
  (R_inner J y z).trans (adjoint_inner_left J (adjoint J z) y)

theorem R_sq (y : Y) : ⟪R J y,y⟫_ℝ = ‖adjoint J y‖^2 := by
  rw [R_inner,real_inner_self_eq_norm_sq]

theorem R_inj (hd : DenseRange J) : Function.Injective (R J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have h := R_sq J y
  rw [hy,inner_zero_left,eq_comm,sq_eq_zero_iff,norm_eq_zero] at h
  apply ext_inner_right ℝ
  intro z
  rw [inner_zero_left]
  refine hd.induction_on z (isClosed_eq (by fun_prop) continuous_const) (fun x => ?_)
  rw [← adjoint_inner_left,h,inner_zero_left]

theorem R_dense (hd : DenseRange J) : DenseRange (R J) := by
  change Dense ((R J).range : Set Y)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure,orthogonal_range]
  have he : adjoint (R J) = R J := by rw [R,adjoint_comp,adjoint_adjoint]
  have hn : (R J).ker = ⊥ := LinearMap.ker_eq_bot.mpr (R_inj J hd)
  rw [he,hn]
  exact Submodule.eq_top_iff'.mpr fun x => by simp

end Ohmic.Fock.Friedrichs
