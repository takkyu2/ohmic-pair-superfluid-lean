module

public import Ohmic.MirrorFixed

/-! A finite spectral measure needs no positive moments to pass to the time continuum. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Bath

variable {k n : ℕ} {a β : ℝ}

theorem total_limit (a : ℝ) :
    Tendsto (fun n => total (n+1) a) atTop (𝓝 1) := by
  have h := fixed a (F:=fun _ _ _ => 1) (f:=fun _ => 1) (c:=1) (by simp)
    (.of_forall fun p => tendsto_const_nhds)
  simpa only [total,mul_one,kernel_unit] using h

theorem test_limit (a : ℝ) {F : Test} {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hb : ∀ n i j, |F n i j| ≤ c)
    (hl : ∀ᵐ p ∂squareTime, Tendsto (fun n => sample (F n) p) atTop (𝓝 (f p))) :
    Tendsto (fun n => ∑ i, ∑ j, coeff (n+1) a (gap i j) * F n i j) atTop
      (𝓝 (∫ p, kernel a p.1 p.2 * f p ∂squareTime)) := by
  have he := (fixed a hb hl).div (tendsto_const_nhds.max (total_limit a))
    (by norm_num : max (1:ℝ) 1 ≠ 0)
  simpa only [coeff,div_mul_eq_mul_div,← sum_div,max_self,div_one] using! he

theorem test_le (a : ℝ) (F : Fin n → Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i j, |F i j| ≤ c) :
    |∑ i, ∑ j, coeff n a (gap i j) * F i j| ≤ c := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ ((mul_le_of_le_one_left hc (coeff_sum n a)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (coeff_nn ..)]
  exact mul_le_mul_of_nonneg_left (hb i j) (coeff_nn ..)

variable (ρ : Measure ℝ) [IsFiniteMeasure ρ]

theorem mix_square (β : ℝ) {f : ℝ × ℝ → ℝ} (hf : BM f) :
    (∫ a, ∫ p, kernel (β*a) p.1 p.2 * f p ∂squareTime ∂ρ) =
      ∫ p, f p ∂mix β ρ := by
  let K (p : ℝ × ℝ × ℝ) := ENNReal.ofReal (kernel (β*p.1) p.2.1 p.2.2)
  let μ := ρ.prod squareTime
  have hK : Measurable K := (kernel_meas β).ennreal_ofReal
  have hl : ∀ᵐ p ∂μ, K p < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := hf.int (mix β ρ)
  rw [mix,integrable_map_measure hf.meas.aestronglyMeasurable measurable_snd.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hK hl] at hi
  simp only [Function.comp_apply] at hi
  change _ = ∫ p, f p ∂(μ.withDensity K).map Prod.snd
  rw [integral_map measurable_snd.aemeasurable hf.meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hK hl]
  unfold μ at hi ⊢
  rw [integral_prod _ hi]
  simp only [K,ENNReal.toReal_ofReal (kernel_pos ..).le,smul_eq_mul]

theorem continuum (β : ℝ) {F : Test} {f : ℝ × ℝ → ℝ} {c : ℝ} (hf : BM f)
    (hc : 0 ≤ c) (hb : ∀ n i j, |F n i j| ≤ c)
    (hl : ∀ᵐ p ∂squareTime, Tendsto (fun n => sample (F n) p) atTop (𝓝 (f p))) :
    Tendsto (fun n => ∑ i, ∑ j, kernelSum ρ β (n+1) (gap i j) * F n i j) atTop
      (𝓝 (∫ p, f p ∂mix β ρ)) := by
  simp_rw [← exchange,← mix_square ρ β hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => c)
    (fun n => ?_) (integrable_const _) (fun n => .of_forall fun a => ?_)
    (.of_forall fun a => test_limit (β*a) hb hl)
  · exact (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (coeff_int ρ β i j).mul_const (F n i j))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact test_le _ _ hc (hb n)

end Ohmic.Mirror
