module

public import Ohmic.SliceTrace

/-! Exact mesh allocation as an integral over a continuous line with fixed initial state. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice
open Phase.Clock.Dyson (cubeTime)

variable {V : Type} [Fintype V] {M k n : ℕ} [NeZero n]

def scan (m : State V M) (F : Tape V n → ℝ) (x : Line V M) : ℝ :=
  if x.1.start = m then sampled F (listAt x n) else 0

theorem scan_meas (m : State V M) (F : Tape V n → ℝ) : Measurable (scan m F) := by
  apply measurable_from_prod_countable_right
  intro w
  have hm : Measurable (fun τ : ℕ → ℝ => fun i : Fin w.n => τ i.val) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply i.val
  have hc : MeasurableSet {τ : ℕ → ℝ | w.start = m} := by
    by_cases h : w.start = m <;> simp [h]
  exact Measurable.ite hc ((sample_meas F w.edge).comp hm) measurable_const

theorem scan_bm (m : State V M) (F : Tape V n → ℝ) : BM (scan m F) := by
  refine ⟨scan_meas m F,∑ x, |F x|,sum_nonneg fun _ _ => abs_nonneg _,fun x => ?_⟩
  unfold scan sampled
  split_ifs
  · exact single_le_sum (f:=fun y => |F y|) (fun _ _ => abs_nonneg _) (mem_univ _)
  all_goals rw [abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _

theorem scan_at (m : State V M) (F : Tape V n → ℝ)
    (l : Fin k → V × V) (t : Fin k → ℝ) :
    scan m F (place k ((m,l),t)) = sampling F l t := by
  have h : (place k ((m,l),t)).1.start = m := rfl
  rw [scan,ite_eq_left h,listAt,time_place]
  rfl

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem scan_integral (r : ℝ) (hr : 0 ≤ r) (m : State V M) (F : Tape V n → ℝ) :
    (∫ x, scan m F x ∂paths V M r) =
      ∑ w, (r/n)^(slots w).card * F w := by
  have h := scan_bm m F
  rw [paths,integral_sum_measure (h.int (paths V M r)),← (allocation r F).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (place_meas _).aemeasurable h.meas.aestronglyMeasurable,clocks,
    integral_prod _ ((h.comp (place_meas k)).int _),integral_count,Fintype.sum_prod_type,
    sum_eq_single m]
  · simp_rw [scan_at]
    rfl
  · intro z _ hz
    have he (l : Fin k → V × V) (t : Fin k → ℝ) : scan m F (place k ((z,l),t)) = 0 :=
      ite_eq_right hz
    simp [he]
  simp

end Ohmic.Mirror
