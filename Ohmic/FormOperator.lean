module

public import Ohmic.FormResolvent

/-! A densely defined self-adjoint operator with domain equal to the range of the inverse. -/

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

variable (hd : DenseRange J) (e : ℝ)

def operator : Y →ₗ.[ℝ] Y where
  domain := (R J).range
  toFun := (LinearEquiv.ofInjective (R J).toLinearMap (R_inj J hd)).symm.toLinearMap +
    (e-1) • (R J).range.subtype

def onto : Y ≃ₗ[ℝ] (operator J hd e).domain :=
  LinearEquiv.ofInjective (R J).toLinearMap (R_inj J hd)

theorem point (y : Y) : (onto J hd e y : Y) = R J y := rfl

theorem action (y : Y) :
    operator J hd e (onto J hd e y) = y + (e-1) • R J y := by
  change (onto J hd e).symm (onto J hd e y) + (e-1) • R J y = _
  rw [LinearEquiv.symm_apply_apply]

theorem operator_sym : (operator J hd e).IsFormalAdjoint (operator J hd e) := by
  intro x y
  obtain ⟨u,rfl⟩ := (onto J hd e).surjective x
  obtain ⟨v,rfl⟩ := (onto J hd e).surjective y
  rw [action,action,point,point,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,R_sym J u v]

theorem graph_test (x y : Y) (h : ∀ z : (operator J hd e).domain,
    ⟪y,(z:Y)⟫_ℝ = ⟪x,operator J hd e z⟫_ℝ) : R J (y - (e-1) • x) = x := by
  apply ext_inner_right ℝ
  intro v
  have hw := h (onto J hd e v)
  rw [point,action,inner_add_right,real_inner_smul_right] at hw
  rw [R_sym,inner_sub_left,real_inner_smul_left]
  linarith only [hw]

theorem self_adjoint : IsSelfAdjoint (operator J hd e) := by
  have ha : Dense ((operator J hd e).domain : Set Y) := R_dense J hd
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (LinearPMap.IsFormalAdjoint.le_adjoint ha (operator_sym J hd e))
  have he (z : (operator J hd e).adjoint.domain) :=
    graph_test J hd e z ((operator J hd e).adjoint z) (LinearPMap.adjoint_isFormalAdjoint ha z)
  refine ⟨fun x hx => ⟨_,he ⟨x,hx⟩⟩,?_⟩
  intro x y hxy
  obtain ⟨v,rfl⟩ := (onto J hd e).surjective y
  have h := R_inj J hd ((he x).trans hxy)
  rw [action,← point J hd e,← hxy,← h]
  abel

end Ohmic.Fock.Friedrichs
