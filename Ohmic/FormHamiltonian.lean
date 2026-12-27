module

public import Ohmic.FormData
public import Ohmic.FormSpectrum

/-! The variational lower edge is the minimum of the spectrum of the represented Hamiltonian. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {ρ : Reservoir Ω}
variable {t U K : ℝ} {T : Spin Ω C}

open scoped InnerProductSpace

/-- The coherent form has a closure whose self-adjoint operator has the stated spectral edge. -/
def represented (T : Spin Ω C) (ρ : Reservoir Ω) (t U : ℝ) : Prop :=
  let e := T.bottom ρ t U
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : CompleteSpace F)
    (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
    (i : (Family C ρ) →ₗ[ℝ] F) (J : F →L[ℝ] Y) (A : Y →ₗ.[ℝ] Y) (B : Y →L[ℝ] Y),
    DenseRange i ∧ Function.Injective J ∧ DenseRange J ∧
    (∀ v, ‖J (i v)‖^2 = size v) ∧ (∀ v, ‖i v‖^2 = T.energy t U v + (1-e) * size v) ∧
    (∀ v, ‖B (J (i v))‖^2 = T.penalty v) ∧
    (∀ x : F, (‖J x‖^2, ‖x‖^2 + (e-1) * ‖J x‖^2, ‖B (J x)‖^2) ∈ closedJoint T ρ t U) ∧
    (∀ x y : Y, (∃ z : A.domain, (z:Y) = x ∧ A z = y) ↔
      ∃ v : F, J v = x ∧ ∀ w : F, ⟪y,J w⟫_ℝ = ⟪v,w⟫_ℝ + (e-1) * ⟪J v,J w⟫_ℝ) ∧
    IsSelfAdjoint A ∧ IsLeast (realSpectrum A) e

theorem representation [Nonempty C] (hr : T.Control K) (ρ : Reservoir Ω) (ht : 0 ≤ t) (hu : 0 ≤ U) :
    represented T ρ t U := by
  obtain ⟨F,gF,iF,cF,Y,gY,iY,cY,i,J,hi,hJ,hc,hg,hn⟩ := completions hr ρ ht hu
  have hs (a : ℝ) (ha : 1 < a) : ∃ x : F, ‖x‖^2 < a * ‖J x‖^2 := by
    obtain ⟨v,_,hv⟩ := (Spin.sharp_micro hr ρ ht hu).test (T.bottom ρ t U + (a-1)) (by linarith)
    obtain ⟨w,rfl⟩ := pack_surj v
    rw [Spin.br_microK,Spin.br_normK] at hv
    refine ⟨i w,?_⟩
    rw [hg,hn,graphEnergy]
    linarith only [hv]
  have hd : DenseRange (J.toLinearMap.comp i) := hJ.comp hi J.continuous
  obtain ⟨B,hB⟩ := contact_operator hr (J.toLinearMap.comp i) hd hn
  exact ⟨F,gF,iF,cF,Y,gY,iY,cY,i,J,operator J hJ (T.bottom ρ t U),B,hi,closable hr ht hu i J hi hg hn,
    hJ,hn,hg,hB,closed_observables i J B hi hg hn hB,graph J hJ _,self_adjoint J hJ _,least J hJ _ hc hs⟩

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

def hasOperator (N : Net V C) (p t U : ℝ) : Prop :=
  represented N.coupled (medium V p) t U

theorem operator_exists [Nonempty C] {N : Net V C} (hr : N.Regular K)
    (p : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ U) : hasOperator N p t U :=
  representation hr.control (medium V p) ht hu

end Ohmic.Fock.Friedrichs
