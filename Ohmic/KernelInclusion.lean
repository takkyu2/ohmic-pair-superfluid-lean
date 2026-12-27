module

public import Ohmic.KernelSpace

/-! The canonical contraction from the form space to the physical space. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open UniformSpace Completion
open scoped InnerProductSpace
open Split

variable {X : Type} {G N H : Ker X} {e : ℝ}

/-- No assumption of closability yet. Both norm identities are on the whole core. -/
theorem inclusion (hn : PSD N) (hg : PSD G) (h : ∀ v, br N v v ≤ br G v v) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : CompleteSpace F)
      (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (ι : Vec X →ₗ[ℝ] F) (J : F →L[ℝ] Y), DenseRange ι ∧ DenseRange J ∧
        (∀ u, ‖J u‖ ≤ ‖u‖) ∧ (∀ v, ‖ι v‖^2 = br G v v) ∧
          (∀ v, ‖J (ι v)‖^2 = br N v v) := by
  obtain ⟨Y,gY,iY,cY,π,hπ,eπ⟩ := complete hn
  let _ := core hg
  let _ : SeminormedAddCommGroup (Vec X) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℝ)
  let _ := InnerProductSpace.ofCore (core hg)
  let R := toComplₗᵢ (𝕜:=ℝ) (E:=Vec X)
  have en (v : Vec X) : ‖v‖^2 = br G v v := by rw [← real_inner_self_eq_norm_sq]; rfl
  have hl (v : Vec X) : ‖π v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    exact le_of_sq_le_sq ((eπ v).trans_le ((h v).trans_eq (en v).symm)) (norm_nonneg _)
  let J := (π.mkContinuous 1 hl).extend R.toContinuousLinearMap
  have hd : DenseRange R := denseRange_coe
  have he (v : Vec X) : J (R v) = π v :=
    ContinuousLinearMap.extend_eq _ (e:=R.toContinuousLinearMap) hd R.isometry.isUniformInducing _
  refine ⟨Completion (Vec X),inferInstance,inferInstance,inferInstance,Y,gY,iY,cY,
    R.toLinearMap,J,hd,?_,?_,?_,?_⟩
  · change Dense (Set.range J)
    refine Dense.mono ?_ (show Dense (Set.range π) from hπ)
    rintro _ ⟨v,rfl⟩
    exact ⟨R v,he v⟩
  · intro u
    refine hd.induction_on u (isClosed_le J.continuous.norm continuous_norm) (fun v => ?_)
    rw [he,R.norm_map]
    simpa only [one_mul] using hl v
  · intro v
    exact (congrArg (· ^ 2) (R.norm_map v)).trans (en v)
  · intro v
    exact (congrArg (fun y => ‖y‖^2) (he v)).trans (eπ v)

end Ohmic.Fock.Friedrichs
