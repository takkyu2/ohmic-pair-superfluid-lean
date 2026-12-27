module

public import Ohmic.LevelTrace
public import Ohmic.Spectrum

/-! Free-bath normalization before integrating over frequencies. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {a : ℝ} {r : ℝ → ℝ}

theorem mix_action (β : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hr : BM r) :
    Integrable (fun ω => action (β*ω) r) ρ ∧
    (∫ ω, action (β*ω) r ∂ρ) =
      ∫ p, (r p.1-r p.2)^2 ∂mix β ρ := by
  let f (p : ℝ × ℝ) := (r p.1-r p.2)^2
  have hf : BM f := ((hr.comp measurable_fst).sub (hr.comp measurable_snd)).pow 2
  let K (p : ℝ × ℝ × ℝ) := ENNReal.ofReal (kernel (β*p.1) p.2.1 p.2.2)
  let μ := ρ.prod times
  have hK : Measurable K := (kernel_meas β).ennreal_ofReal
  have hl : ∀ᵐ p ∂μ, K p < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := hf.int (mix β ρ)
  rw [mix,integrable_map_measure hf.meas.aestronglyMeasurable measurable_snd.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hK hl] at hi
  simp only [Function.comp_apply] at hi
  unfold μ at hi
  constructor
  · simpa only [K,ENNReal.toReal_ofReal (kernel_pos ..).le,smul_eq_mul,f,action]
      using hi.integral_prod_left
  change _ = ∫ p, f p ∂(μ.withDensity K).map Prod.snd
  rw [integral_map measurable_snd.aemeasurable hf.meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hK hl]
  unfold μ
  rw [integral_prod _ hi]
  simp only [K,ENNReal.toReal_ofReal (kernel_pos ..).le,smul_eq_mul,f,action]

theorem rescale (a : ℝ) (r : ℝ → ℝ) {ω : ℝ} (hw : 0 < ω) :
    action a (fun t => r t / √ω) = action a r / ω := by
  have hd (x y : ℝ) : (x/√ω-y/√ω)^2 = (x-y)^2/ω := by
    rw [← sub_div,div_pow,Real.sq_sqrt hw.le]
  simp only [action,hd,← mul_div_assoc,integral_div]

theorem scaled (hr : BM r) (ω : ℝ) : BM (fun t => r t / √ω) := by
  simpa only [div_eq_mul_inv] using hr.mul (BM.const (√ω)⁻¹)

theorem positive_ohmic (α w : ℝ) : ∀ᵐ ω ∂ohmic α w, 0 < ω :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

end Ohmic.Level
