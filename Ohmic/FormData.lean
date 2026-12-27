module

public import Ohmic.FormContact

/-! Joint limits of norm squared, energy and contact, including all vectors in the closed domain. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {ρ : Reservoir Ω}
variable {t U K : ℝ} {T : Spin Ω C}

def closedJoint (T : Spin Ω C) (ρ : Reservoir Ω) (t U : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure (Set.range fun v : Family C ρ => (size v,T.energy t U v,T.penalty v))

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace F] [CompleteSpace Y] in
theorem closed_observables (i : Family C ρ →ₗ[ℝ] F) (J : F →L[ℝ] Y) (B : Y →L[ℝ] Y)
    (hi : DenseRange i) (hg : ∀ v, ‖i v‖^2 = graphEnergy T t U v)
    (hn : ∀ v, ‖J (i v)‖^2 = size v) (hb : ∀ v, ‖B (J (i v))‖^2 = T.penalty v) (x : F) :
    (‖J x‖^2, ‖x‖^2 + (T.bottom ρ t U - 1) * ‖J x‖^2, ‖B (J x)‖^2) ∈ closedJoint T ρ t U := by
  let f (v : F) := (‖J v‖^2, ‖v‖^2 + (T.bottom ρ t U - 1) * ‖J v‖^2, ‖B (J v)‖^2)
  have hc : Continuous f := by unfold f; fun_prop
  have hcl : IsClosed (closedJoint T ρ t U) := isClosed_closure
  refine hi.induction_on x (hcl.preimage hc) fun v => ?_
  apply subset_closure
  refine ⟨v,?_⟩
  simp only [hb,hg,hn,graphEnergy,Prod.mk.injEq,true_and,and_true]
  ring

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

def closedData (T : Net V C) (p t U : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure (Set.range fun v : C → Packet V p => (size v,T.energy t U v,T.penalty v))

end Ohmic.Fock.Friedrichs
