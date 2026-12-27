module

public import Ohmic.SliceAction

/-! Convergence of the diagonal action by inserting a single observation time. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

open Phase.Clock.Dyson (tick_order)
variable {x : Line V M}

omit [Fintype V] in
theorem observe_state {s : ℝ} (h : regular x) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hne : ∀ j, time x j ≠ s) :
    ∀ᶠ n in atTop, tape x (n+1) (bin (n+1) s) = none ∧
      pack M (stock x.1.start (tape x (n+1)) (bin (n+1) s).val) = state x s := by
  have he (j : Fin x.1.n) : ∀ᶠ n in atTop,
      let u := bin (n+1) (time x j)
      let v := bin (n+1) s
      u ≠ v ∧ (u.val < v.val ↔ time x j < s) := by
    have hi := Set.Ioo_subset_Ico_self (h.1 j)
    have ht := Set.Ioo_subset_Ico_self hs
    rcases (hne j).lt_or_gt with hj|hj
    · filter_upwards [tick_order 1 hi ht hj] with n hn
      have hlt : (bin (n+1) (time x j)).val < (bin (n+1) s).val := by
        rw [bin_eq,bin_eq]
        exact hn
      exact ⟨(Fin.lt_def.mpr hlt).ne,iff_of_true hlt hj⟩
    · filter_upwards [tick_order 1 ht hi hj] with n hn
      have hlt : (bin (n+1) s).val < (bin (n+1) (time x j)).val := by
        rw [bin_eq,bin_eq]
        exact hn
      exact ⟨(Fin.lt_def.mpr hlt).ne',iff_of_false hlt.not_gt hj.not_gt⟩
  filter_upwards [sorted_ev h,eventually_all.mpr he] with n ho hn
  have ht : tape x (n+1) (bin (n+1) s) = none := by
    unfold tape assign
    rw [dite_eq_right (show ¬ ∃ j, indexOf (listAt x (n+1)) j = bin (n+1) s from
      fun ⟨j,hj⟩ => (hn j).1 hj)]
  refine ⟨ht,?_⟩
  rw [stock_at ho _ s (fun j => (hn j).2)]
  rfl

omit [Fintype V] in
theorem observe {s : ℝ} (h : regular x) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hne : ∀ j, time x j ≠ s) :
    ∀ᶠ n in atTop, energy D x (n+1) (bin (n+1) s) = D.U (state x s) := by
  filter_upwards [observe_state h hs hne] with n hn
  rw [energy,price,hn.1,ite_eq_left rfl,hn.2]

def size := ∑ m, |D.U m|

theorem size_pos : 0 ≤ size D := sum_nonneg fun _ _ => abs_nonneg _

theorem price_le (q : V → ℤ) (b : Arc V) : |price D q b| ≤ size D := by
  unfold price
  split
  · exact single_le_sum (f := fun m => |D.U m|) (fun _ _ => abs_nonneg _) (mem_univ _)
  · rw [abs_zero]
    exact size_pos _

theorem energy_limit (h : regular x) :
    Tendsto (fun n => average D x (n+1)) atTop
      (𝓝 (∫ s, D.U (state x s) ∂unitTime)) := by
  simp only [average,← bin_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => size D)
    (fun n => ((measurable_of_countable (energy D x (n+1))).comp bin_meas).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun i => (Real.norm_eq_abs _).trans_le (price_le D _ _)) ?_
  have ht (j : Fin x.1.n) : ∀ᵐ s ∂unitTime, time x j ≠ s := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    have he : {s | time x j = s} = {time x j} := Set.ext fun _ => eq_comm
    rw [he,unitTime,measure_singleton]
  have hi : ∀ᵐ s ∂unitTime, s ∈ Set.Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,ae_all_iff.mpr ht] with s hs hn
  exact tendsto_const_nhds.congr' ((observe D h hs hn).mono fun _ he => he.symm)

end Ohmic.Slice
