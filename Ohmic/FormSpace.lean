module

public import Ohmic.KernelInclusion
public import Ohmic.SpinForm
public import Ohmic.Transfer

/-! Shift the semibounded microscopic form so that the bottom becomes one. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {ρ : Reservoir Ω}
variable {t U K : ℝ} {T : Spin Ω C}

def flatten {C X : Type} [Fintype C] : (C → Vec X) →ₗ[ℝ] Vec (C × X) where
  toFun := pack
  map_add' v w := by simp [pack,Finset.sum_add_distrib]
  map_smul' c v := by simp [pack,Finset.smul_sum]

def graphEnergy (T : Spin Ω C) (t U : ℝ) (v : Family C ρ) :=
  T.energy t U v + (1 - T.bottom ρ t U) * size v

theorem completions [Nonempty C] (hr : T.Control K) (ρ : Reservoir Ω) (ht : 0 ≤ t) (hu : 0 ≤ U) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : CompleteSpace F)
      (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (i : Family C ρ →ₗ[ℝ] F) (J : F →L[ℝ] Y), DenseRange i ∧ DenseRange J ∧
        (∀ u, ‖J u‖ ≤ ‖u‖) ∧ (∀ v, ‖i v‖^2 = graphEnergy T t U v) ∧
          (∀ v, ‖J (i v)‖^2 = size v) := by
  have h := Spin.sharp_micro hr ρ ht hu
  have hl (x : Vec (Spin.Atom C ρ)) :
      br Spin.normK x x ≤ br (fun a b => Spin.normK a b +
        (T.microK ρ t U a b - T.bottom ρ t U * Spin.normK a b)) x x := by
    rw [br_plus]
    exact le_add_of_nonneg_right (h.bound.nn x)
  obtain ⟨F,gF,iF,cF,Y,gY,iY,cY,R,J,hR,hJ,hc,hg,hn⟩ :=
    inclusion h.norm (h.norm.add h.bound) hl
  refine ⟨F,gF,iF,cF,Y,gY,iY,cY,R.comp flatten,J,?_,hJ,hc,?_,?_⟩
  · change Dense (Set.range (R.comp flatten))
    refine Dense.mono ?_ hR
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := pack_surj v
    exact ⟨w,rfl⟩
  · intro v
    change ‖R (pack v)‖^2 = _
    rw [hg,br_plus,br_minus,br_mul,Spin.br_normK,Spin.br_microK,graphEnergy]
    ring
  · exact fun v => (hn (pack v)).trans (Spin.br_normK v)

end Ohmic.Fock.Friedrichs
