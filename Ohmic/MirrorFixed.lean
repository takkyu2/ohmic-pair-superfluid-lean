module

public import Ohmic.MirrorAverage

/-! The normalized oscillator as the limit of the finite time averages at fixed frequency. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Bath

variable {k n : ℕ} {a β : ℝ}

open Slice (bin)

theorem times_ae : ∀ᵐ p ∂squareTime, p.1 ∈ Set.Ioo (0:ℝ) 1 ∧ p.2 ∈ Set.Ioo (0:ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_time).and
    (Measure.quasiMeasurePreserving_snd.ae ae_time)

theorem kernel_continuous (a : ℝ) : Continuous (fun p : ℝ × ℝ => kernel a p.1 p.2) := by
  unfold kernel wave
  fun_prop

theorem kernel_bounded (a : ℝ) :
    ∃ b : ℝ, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖kernel a s t‖ ≤ b := by
  obtain ⟨b,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((kernel_continuous a).continuousOn (s:=Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1))
  exact ⟨b,fun s hs t ht => h (s,t) ⟨hs,ht⟩⟩

theorem kernel_unit (a : ℝ) :
    ∫ p, kernel a p.1 p.2 ∂squareTime = 1 := by
  obtain ⟨b,hb⟩ := kernel_bounded a
  have h : Integrable (fun p : ℝ × ℝ => kernel a p.1 p.2) squareTime := by
    refine (integrable_const b).mono' (kernel_continuous a).aestronglyMeasurable ?_
    filter_upwards [times_ae] with p hp
    exact hb _ (Set.Ioo_subset_Icc_self hp.1) _ (Set.Ioo_subset_Icc_self hp.2)
  rw [integral_prod _ h]
  calc
    _ = ∫ _ : ℝ, (1:ℝ) ∂unitTime :=
      integral_congr_ae (ae_time.mono fun _ hs => row a (Set.Ioo_subset_Icc_self hs))
    _ = _ := by simp

abbrev Test := ∀ n : ℕ, Fin (n+1) → Fin (n+1) → ℝ

def oscillator (a : ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  kernel a (coord (bin (n+1) p.1)) (coord (bin (n+1) p.2))

theorem fixed (a : ℝ) {F : Test} {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hb : ∀ n i j, |F n i j| ≤ c)
    (hl : ∀ᵐ p ∂squareTime, Tendsto (fun n => sample (F n) p) atTop (𝓝 (f p))) :
    Tendsto (fun n => ∑ i, ∑ j, raw (n+1) a (gap i j) * F n i j) atTop
      (𝓝 (∫ p, kernel a p.1 p.2 * f p ∂squareTime)) := by
  have he (n) : ∑ i, ∑ j, raw (n+1) a (gap i j) * F n i j =
      ∫ p, oscillator a n p * sample (F n) p ∂squareTime := by
    change _ = ∫ p, sample (fun i j => kernel a (coord i) (coord j) * F n i j) p ∂squareTime
    rw [square_avg (fun i j => kernel a (coord i) (coord j) * F n i j)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [raw_eq,div_mul_eq_mul_div]
  simp_rw [he]
  obtain ⟨b,hb'⟩ := kernel_bounded a
  refine tendsto_integral_of_dominated_convergence (fun _ => b*c)
    (fun n => (sample_bm (fun i j => kernel a (coord i) (coord j) * F n i j)).meas.aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun p => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul (hb' _ (coord_range _) _ (coord_range _))
      (by rw [Real.norm_eq_abs]; exact hb n _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hb' 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩))
  filter_upwards [times_ae,hl] with p hp h
  exact ((kernel_continuous a).continuousAt.tendsto.comp
    ((coord_limit hp.1).prodMk_nhds (coord_limit hp.2))).mul h

end Ohmic.Mirror
