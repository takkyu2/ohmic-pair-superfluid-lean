module

public import Ohmic.FormOperator

/-! The graph is exactly the operator represented by the closed shifted form. -/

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

/-- Real spectral parameters with no everywhere defined bounded two-sided inverse. -/
def realSpectrum (A : Y →ₗ.[ℝ] Y) : Set ℝ :=
  {z | ¬ ∃ B : Y →L[ℝ] Y, (∀ y, ∃ x : A.domain, (x:Y) = B y ∧ A x - z • (x:Y) = y) ∧
    ∀ x : A.domain, B (A x - z • (x:Y)) = (x:Y)}

variable (hd : DenseRange J) (e : ℝ)

theorem graph (x y : Y) :
    (∃ z : (operator J hd e).domain, (z:Y) = x ∧ operator J hd e z = y) ↔
      ∃ v : F, J v = x ∧ ∀ w : F,
        ⟪y,J w⟫_ℝ = ⟪v,w⟫_ℝ + (e-1) * ⟪J v,J w⟫_ℝ := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    obtain ⟨u,rfl⟩ := (onto J hd e).surjective z
    refine ⟨adjoint J u,rfl,fun w => ?_⟩
    rw [action,inner_add_left,real_inner_smul_left,adjoint_inner_left]
    rfl
  rintro ⟨v,rfl,h⟩
  let u := y - (e-1) • J v
  have he : adjoint J u = v := by
    apply ext_inner_right ℝ
    intro w
    rw [adjoint_inner_left,show u = y - (e-1) • J v from rfl,inner_sub_left,real_inner_smul_left,h]
    abel
  have hr : R J u = J v := congrArg J he
  refine ⟨onto J hd e u,hr,?_⟩
  rw [action,hr]
  exact sub_add_cancel _ _

end Ohmic.Fock.Friedrichs
