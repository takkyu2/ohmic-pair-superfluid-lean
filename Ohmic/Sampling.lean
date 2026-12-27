module

public import Ohmic.TagsOrder

/-! Observation at a generic time resolves all finitely many earlier jumps and tends to that time. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory
open Set (Ico)

variable {B n k : ℕ} [NeZero B] {s t : ℝ}

theorem eventually_past (B : ℕ) [NeZero B] (hs : s ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Ico (0:ℝ) 1) (h : s ≠ t) :
    ∀ᶠ n in atTop, tick B n s < elapsed (observer B n t) ↔ s < t := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [(gap_limit B h).eventually (eventually_gt_atTop ((B:ℝ)+1))] with n hn
    have he : (tick B n s:ℝ) < elapsed (observer B n t) := by
      linarith only [hn,(tick_bounds B n hs).1,(observer_bounds B n ht).2]
    exact iff_of_true (by exact_mod_cast he) h
  filter_upwards [(gap_limit B h).eventually (eventually_gt_atTop ((B:ℝ)+1))] with n hn
  have he : (elapsed (observer B n t):ℝ) < tick B n s := by
    linarith only [hn,(tick_bounds B n hs).2,(observer_bounds B n ht).1]
  exact iff_of_false (not_lt.mpr (by exact_mod_cast he.le)) (not_lt.mpr h.le)

theorem past_ae {u : Fin k → ℝ} (hu : properTimes u) (B : ℕ) [NeZero B] :
    ∀ᵐ t ∂unitTime, ∀ᶠ n in atTop, ∀ i : Fin k,
      rank (ticks B n u i) < elapsed (observer B n t) ↔ u i < t := by
  have he (i) : ∀ᵐ t ∂unitTime, u i ≠ t := by
    rw [unitTime,ae_iff]
    simp only [ne_eq,not_not,eq_comm (a:=u i)]
    exact measure_singleton (u i)
  filter_upwards [ae_all_iff.mpr he,unit_ae] with t ht h
  exact eventually_all.mpr fun i => eventually_past B (hu.1 i) h (ht i)

omit [NeZero B] in
theorem midpoint (a : Time B n) :
    instant B n a = ((rank a:ℝ)+1/2) / ↑(B*(n+1)) := by
  simp [instant,rank,cell,div_eq_mul_inv]

theorem sample_time (B : ℕ) [NeZero B] (ht : t ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n : ℕ => instant B (n+1) (observer B n t)) atTop (𝓝 t) := by
  have he := ((gap_limit B (zero_lt_one : (0:ℝ) < 1)).inv_tendsto_atTop).comp
    (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n : ℕ => (↑(B*(n+2)):ℝ)⁻¹) atTop (𝓝 0) := by
    simp only [Function.comp_def,sub_zero,one_mul] at he
    exact he
  have h₁ := (tendsto_const_nhds (x:=t)).sub hd
  have h₂ := (tendsto_const_nhds (x:=t)).add hd
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun n => ?_) (fun n => ?_)
  · rw [midpoint,le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos B) (by omega))),
      sub_mul,inv_mul_cancel₀ (by exact_mod_cast (Nat.mul_pos (NeZero.pos B)
        (show 0 < n+2 by omega)).ne')]
    have h : t*↑(B*(n+2)) < (rank (observer B n t):ℝ)+1 := (tick_bounds B (n+1) ht).2
    linarith
  rw [midpoint,div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos B) (by omega))),
    add_mul,inv_mul_cancel₀ (by exact_mod_cast (Nat.mul_pos (NeZero.pos B)
      (show 0 < n+2 by omega)).ne')]
  have h : (rank (observer B n t):ℝ) ≤ t*↑(B*(n+2)) := (tick_bounds B (n+1) ht).1
  linarith

end Clock.Dyson

end Phase
end Ohmic
