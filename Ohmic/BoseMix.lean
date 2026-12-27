module

public import Ohmic.ThermalSite

/-! The same continuum reorganization measure as in the winding theorem, at inverse temperature one. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory
open Set (Ioi)

variable {f : ℝ × ℝ → ℝ}

theorem mix_general (β : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hf : BM f) :
    ∫ p, f p ∂Bath.mix β ρ =
      ∫ s, ∫ t, (∫ a, Bath.kernel (β*a) s t ∂ρ) * f (s,t) ∂unitTime ∂unitTime := by
  let K (p : ℝ × ℝ × ℝ) := ENNReal.ofReal (Bath.kernel (β*p.1) p.2.1 p.2.2)
  let μ := ρ.prod (unitTime.prod unitTime)
  have hK : Measurable K := (Bath.kernel_meas β).ennreal_ofReal
  have hl : ∀ᵐ p ∂μ, K p < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := hf.int (Bath.mix β ρ)
  rw [Bath.mix,integrable_map_measure hf.meas.aestronglyMeasurable measurable_snd.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hK hl] at hi
  simp only [Function.comp_apply] at hi
  change ∫ p, f p ∂(μ.withDensity K).map Prod.snd = _
  rw [integral_map measurable_snd.aemeasurable hf.meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hK hl]
  unfold μ at hi ⊢
  rw [integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right]
  simp only [K,ENNReal.toReal_ofReal (Bath.kernel_pos ..).le,
    smul_eq_mul,integral_mul_const]

theorem mix_formula (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hf : BM f) :
    ∫ p, f p ∂Bath.mix 1 ρ =
      ∫ s, ∫ t, (∫ a, Bath.kernel a s t ∂ρ) * f (s,t) ∂unitTime ∂unitTime := by
  simpa only [one_mul] using mix_general 1 ρ hf

theorem kernel_formula {α w : ℝ} (ha : 0 ≤ α) (hw : 0 < w) (s t : ℝ) :
    ∫ a, Bath.kernel a s t ∂Bath.ohmic α w = (2*α*w) * profile w s t := by
  have h : Measurable (fun a : ℝ => ENNReal.ofReal (2*α*Real.exp (-(w⁻¹)*a))) := by fun_prop
  rw [Bath.ohmic,integral_withDensity_eq_integral_toReal_smul h
    (.of_forall fun _ => ENNReal.ofReal_lt_top),profile,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,response]
  field_simp

theorem physical_mix {m : Matter} (hm : m.Proper) (hf : BM f) :
    ∫ p, f p ∂Bath.mix 1 (Bath.ohmic m.alpha m.w) =
      m.C ^ 2 * ∫ s, ∫ t, profile m.w s t * f (s,t) ∂unitTime ∂unitTime := by
  obtain ⟨_,ha,he,_⟩ := m.physical_parameters hm
  let _ : IsFiniteMeasure (Bath.ohmic m.alpha m.w) :=
    ⟨by rw [Bath.ohmic_mass ha.le hm.low]; exact ENNReal.ofReal_lt_top⟩
  rw [mix_formula _ hf]
  simp only [kernel_formula ha.le hm.low,he,mul_assoc,integral_const_mul]

end Micro

end Clock.Dyson

end Phase
end Ohmic
