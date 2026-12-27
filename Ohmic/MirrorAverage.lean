module

public import Ohmic.MirrorKernel
public import Ohmic.SliceAllocate

/-! Averaging on the time square and convergence of the sampled time coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Bath

variable {k n : ℕ} {a β : ℝ}

open Slice (bin bin_eq bin_meas bin_integral)

def coord (i : Fin n) := (i.val:ℝ) / n

theorem coord_range (i : Fin n) : coord i ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt i.isLt)
  exact ⟨by unfold coord; positivity,(div_le_one hn).mpr (by exact_mod_cast i.isLt.le)⟩

theorem coord_limit {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => coord (bin (n+1) s)) atTop (𝓝 s) := by
  have hi : Tendsto (fun n : ℕ => ((↑(n+1) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n : ℕ => s - ((↑(n+1) : ℝ))⁻¹)
    (h:=fun _ => s) (by simpa using hi.const_sub s) tendsto_const_nhds ?_ ?_
  · intro n
    have h := Phase.Clock.Dyson.tick_bounds 1 n (Set.Ioo_subset_Ico_self hs)
    rw [one_mul] at h
    change s - ((↑(n+1) : ℝ))⁻¹ ≤ coord (bin (n+1) s)
    rw [coord,bin_eq,le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
    exact sub_le_iff_le_add.mpr h.2.le
  intro n
  have h := Phase.Clock.Dyson.tick_bounds 1 n (Set.Ioo_subset_Ico_self hs)
  rw [one_mul] at h
  change coord (bin (n+1) s) ≤ s
  rw [coord,bin_eq,div_le_iff₀ (by positivity)]
  exact h.1

def sample (F : Fin n → Fin n → ℝ) [NeZero n] (p : ℝ × ℝ) :=
  F (bin n p.1) (bin n p.2)

abbrev squareTime := unitTime.prod unitTime

theorem sample_bm [NeZero n] (F : Fin n → Fin n → ℝ) : BM (sample F) :=
  (BM.finite (fun p : Fin n × Fin n => F p.1 p.2)).comp
    ((bin_meas.comp measurable_fst).prodMk (bin_meas.comp measurable_snd))

theorem square_avg [NeZero n] (F : Fin n → Fin n → ℝ) :
    ∫ p, sample F p ∂squareTime = ∑ i, ∑ j, F i j / (n:ℝ)^2 := by
  rw [integral_prod _ ((sample_bm F).int _)]
  have h (s) : ∫ t, sample F (s,t) ∂unitTime = (n:ℝ)⁻¹ * ∑ j, F (bin n s) j :=
    bin_integral (F (bin n s))
  simp_rw [h]
  rw [integral_const_mul,bin_integral (fun i => ∑ j, F i j)]
  simp only [← sum_div]
  ring

theorem raw_eq (a : ℝ) (i j : Fin n) :
    raw n a (gap i j) = kernel a (coord i) (coord j) / (n:ℝ)^2 := by
  rw [raw,kernel,coord,coord,gap,← sub_div,abs_div,show |(n:ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg _)]

end Ohmic.Mirror
