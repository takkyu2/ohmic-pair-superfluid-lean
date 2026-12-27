module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Ohmic.Scalars

/- Name the standard instances so their kernel references are independent
of the order of elaboration and of the file boundaries. -/
scoped instance two : Nat.AtLeastTwo 2 := inferInstance
scoped instance four : Nat.AtLeastTwo 4 := inferInstance
scoped instance (priority := high) scaling {X : Type} [MeasurableSpace X] :
    SMul ℝ≥0∞ (Measure X) := inferInstance

end Ohmic.Scalars
