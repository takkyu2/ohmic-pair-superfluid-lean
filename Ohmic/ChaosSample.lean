module

public import Ohmic.ChaosBasis
public import Mathlib.MeasureTheory.Function.L2Space

/-! Joining disjoint number sectors into a single measure space. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

abbrev Sample (Ω : Type) := Σ n : ℕ, (Fin n → Ω)

def append (n : ℕ) (x : Fin n → Ω) : Sample Ω := ⟨n,x⟩

theorem append_meas (n : ℕ) : Measurable (append (Ω:=Ω) n) := by
  intro s hs
  change MeasurableSet[⨅ n, (inferInstance : MeasurableSpace (Fin n → Ω)).map (append n)] s at hs
  rw [MeasurableSpace.measurableSet_iInf] at hs
  exact hs n

theorem sample_meas {Y : Type} [MeasurableSpace Y] {F : Sample Ω → Y}
    (h : ∀ n, Measurable (fun x => F (append n x))) : Measurable F := by
  intro s hs
  change MeasurableSet[⨅ n, (inferInstance : MeasurableSpace (Fin n → Ω)).map (append n)] (F ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  exact fun n => h n hs

def joined (b : Reservoir Ω) : Measure (Sample Ω) :=
  Measure.sum fun n => (space b n).map (append n)

theorem almost {P : Sample Ω → Prop} (h : ∀ n, ∀ᵐ x ∂space b n, P (append n x))
    (hm : MeasurableSet {p | P p}) : ∀ᵐ p ∂joined b, P p := by
  rw [joined,Measure.ae_sum_iff]
  exact fun n => (ae_map_iff (append_meas n).aemeasurable hm).mpr (h n)

end Ohmic.Fock.Chaos
