module

public import Ohmic.ChaosPackets

/-! Permutation symmetry, free energy and splitting off one coordinate. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {n : ℕ}

def zero (Ω : Type) [MeasurableSpace Ω] : Source Ω := ⟨fun _ => 0,BM.const 0⟩

def weight (b : Reservoir Ω) (n : ℕ) (x : Fin n → Ω) := 1 + ∑ j, b.ω (x j)

theorem weight_pos (b : Reservoir Ω) (n : ℕ) (x : Fin n → Ω) : 0 < weight b n x :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => (b.pos _).le)

theorem weight_meas (b : Reservoir Ω) (n : ℕ) : Measurable (weight b n) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
    b.meas.comp (measurable_pi_apply j))

theorem weight_reorder (b : Reservoir Ω) (e : Equiv.Perm (Fin n)) (x : Fin n → Ω) :
    weight b n (x ∘ e) = weight b n x := by
  exact congrArg (1 + ·) (Equiv.sum_comp e fun j => b.ω (x j))

def Symmetric (X : Wave Ω) : Prop :=
  ∀ n (e : Equiv.Perm (Fin n)) (x : Fin n → Ω), X n (x ∘ e) = X n x

theorem packet_symm (v : Vec (Cloud b)) : Symmetric (packet v) := by
  intro n e x
  simp only [packet,symmetric]

def reindex (Ω : Type) [MeasurableSpace Ω] (e : Equiv.Perm (Fin n)) :=
  MeasurableEquiv.piCongrLeft (fun _ => Ω) e.symm

theorem reorder (e : Equiv.Perm (Fin n)) (x : Fin n → Ω) :
    reindex Ω e x = x ∘ e := by
  funext j
  obtain ⟨i,rfl⟩ := e.symm.surjective j
  rw [reindex,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  simp

theorem mp (b : Reservoir Ω) (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (reindex Ω e) (space b n) (space b n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => b.μ) e.symm

def separate (Ω : Type) [MeasurableSpace Ω] (n : ℕ) :
    Ω × (Fin n → Ω) ≃ᵐ (Fin (n+1) → Ω) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0).symm

theorem separate_apply (p : Ω × (Fin n → Ω)) : separate Ω n p = Fin.cons p.1 p.2 := by
  rw [separate, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α:=fun _ : Fin (n+1) => Ω) 0 p.1 p.2 = _
  simp

theorem separate_mp (b : Reservoir Ω) (n : ℕ) :
    MeasurePreserving (separate Ω n) (b.μ.prod (space b n)) (space b (n+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => b.μ) 0).symm

end Ohmic.Fock.Chaos
