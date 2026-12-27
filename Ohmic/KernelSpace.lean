module

public import Ohmic.Sharp
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! Real Hilbert completion of a positive kernel on the coherent span. -/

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

@[instance_reducible] def core (h : PSD N) : PreInnerProductSpace.Core ℝ (Vec X) where
  inner := br N
  conj_inner_symm x y := h.swap y x
  re_inner_nonneg := h.nn
  add_left := br_add N
  smul_left x y r := br_smul N r x y

theorem complete (h : PSD N) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (ι : Vec X →ₗ[ℝ] Y), DenseRange ι ∧ ∀ v, ‖ι v‖^2 = br N v v := by
  let _ := core h
  let _ : SeminormedAddCommGroup (Vec X) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℝ)
  let _ := InnerProductSpace.ofCore (core h)
  let R := toComplₗᵢ (𝕜:=ℝ) (E:=Vec X)
  refine ⟨Completion (Vec X),inferInstance,inferInstance,inferInstance,R.toLinearMap,
    denseRange_coe,fun v => ?_⟩
  change ‖R v‖^2 = _
  rw [R.norm_map,← real_inner_self_eq_norm_sq]
  rfl

end Ohmic.Fock.Friedrichs
