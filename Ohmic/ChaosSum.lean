module

public import Ohmic.ChaosSample

/-! Integration and absolute convergence on the disjoint union. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {F G : Sample Ω → ℝ}

theorem parts_int (h : Integrable F (joined b)) (n : ℕ) :
    Integrable (fun x => F (append n x)) (space b n) := by
  have hh := (integrable_sum_measure_iff.mp h).1 n
  exact (integrable_map_measure hh.aestronglyMeasurable
    (append_meas n).aemeasurable).mp hh

theorem joined_int (hF : Measurable F)
    (hi : ∀ n, Integrable (fun x => F (append n x)) (space b n))
    (hs : Summable (fun n => ∫ x, |F (append n x)| ∂space b n)) :
    Integrable F (joined b) := by
  refine integrable_sum_measure (fun n =>
    (integrable_map_measure hF.aestronglyMeasurable (append_meas n).aemeasurable).mpr
      (hi n)) ?_
  have hu : Measurable (fun p => |F p|) := continuous_abs.measurable.comp hF
  simp only [Real.norm_eq_abs,integral_map_of_stronglyMeasurable (append_meas _)
    hu.stronglyMeasurable]
  exact hs

theorem joined_sum (h : Integrable F (joined b)) :
    HasSum (fun n => ∫ x, F (append n x) ∂space b n) (∫ p, F p ∂joined b) := by
  have hs := integrable_sum_measure_iff.mp h
  rw [joined,integral_sum_measure h]
  have hb : Summable (fun n => ∫ p, F p ∂(space b n).map (append n)) :=
    Summable.of_norm_bounded hs.2 (fun _ => norm_integral_le_integral_norm _)
  refine hb.hasSum.congr_fun fun n => ?_
  exact (integral_map (append_meas n).aemeasurable (hs.1 n).aestronglyMeasurable).symm

end Ohmic.Fock.Chaos
