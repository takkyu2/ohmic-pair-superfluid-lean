module

public import Ohmic.Scalars
public import Ohmic.Oscillator
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Free-bath-normalized retarded measure

ρ is the reorganization measure J(dω)/(πω). Its total mass is the counterterm.
The normalization of each oscillator is done before mixing with the spectrum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

namespace Bath

def mix (β : ℝ) (ρ : Measure ℝ) : Measure (ℝ × ℝ) :=
  ((ρ.prod (unitTime.prod unitTime)).withDensity fun p =>
    ENNReal.ofReal (kernel (β * p.1) p.2.1 p.2.2)).map Prod.snd

def ohmic (α ωc : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ω =>
    ENNReal.ofReal (2 * α * Real.exp (-(ωc⁻¹) * ω))

variable (β : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]

theorem mix_rect {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    mix β ρ (A ×ˢ B) =
      ∫⁻ ω, ∫⁻ s in A, ∫⁻ t in B, ENNReal.ofReal (kernel (β * ω) s t) ∂unitTime
        ∂unitTime ∂ρ := by
  rw [mix, Measure.map_apply measurable_snd (ha.prod hb), withDensity_apply _
    ((ha.prod hb).preimage measurable_snd)]
  have e : (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) ⁻¹' (A ×ˢ B) = univ ×ˢ A ×ˢ B := by
    ext; simp
  rw [e,setLIntegral_prod _ (kernel_meas β).ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards with ω
  exact setLIntegral_prod _
    (((kernel_meas β).ennreal_ofReal.comp (measurable_prodMk_left (x := ω))).aemeasurable)

theorem fst : (mix β ρ).map Prod.fst = ρ univ • unitTime := by
  ext A ha
  rw [Measure.map_apply measurable_fst ha,smul_apply, smul_eq_mul]
  have e : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A = A ×ˢ univ := by ext; simp
  rw [e, mix_rect β ρ ha MeasurableSet.univ]
  calc
    _ = ∫⁻ _ω, ∫⁻ _s in A, (1 : ℝ≥0∞) ∂unitTime ∂ρ := by
      refine lintegral_congr_ae (.of_forall fun ω => lintegral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae ae_time] with s hs
      simp only [Measure.restrict_univ]
      exact lrow _ (Ioo_subset_Icc_self hs)
    _ = _ := by simp [mul_comm]

theorem snd : (mix β ρ).map Prod.snd = ρ univ • unitTime := by
  ext A ha
  rw [← fst β ρ, Measure.map_apply measurable_snd ha,Measure.map_apply measurable_fst ha]
  have e : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A = A ×ˢ univ := by ext; simp
  have d : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' A = univ ×ˢ A := by ext; simp
  rw [e,d, mix_rect β ρ ha MeasurableSet.univ, mix_rect β ρ MeasurableSet.univ ha]
  refine lintegral_congr_ae (.of_forall fun ω => ?_)
  have h : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (kernel (β*ω) p.1 p.2)) :=
    (kernel_meas β).ennreal_ofReal.comp (measurable_prodMk_left (x := ω))
  dsimp only
  rw [← lintegral_prod (fun p => ENNReal.ofReal (kernel (β*ω) p.1 p.2)) h.aemeasurable,
    lintegral_prod_symm _ h.aemeasurable]
  exact lintegral_congr_ae (.of_forall fun s => lintegral_congr_ae <| .of_forall fun t => by
    simp only [kernel_symm (β*ω) t s])

theorem mass : mix β ρ univ = ρ univ := by
  have h := congrArg (fun μ : Measure ℝ => μ univ) (fst β ρ)
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h

instance mixFinite : IsFiniteMeasure (mix β ρ) :=
  ⟨by rw [mass]; exact measure_lt_top _ _⟩

omit [IsFiniteMeasure ρ] in
theorem active (hρ : 0 < ρ univ) {A B : Set ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : 0 < unitTime A) (hb' : 0 < unitTime B) : 0 < mix β ρ (A ×ˢ B) := by
  rw [mix, Measure.map_apply measurable_snd (ha.prod hb)]
  apply pos_iff_ne_zero.mpr
  intro h
  have e := withDensity_absolutelyContinuous' (kernel_meas β).ennreal_ofReal.aemeasurable
    (.of_forall fun p => (ENNReal.ofReal_pos.mpr (kernel_pos _ _ _)).ne') h
  have he : (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) ⁻¹' (A ×ˢ B) = univ ×ˢ A ×ˢ B := by
    ext; simp
  rw [he, Measure.prod_prod, Measure.prod_prod] at e
  exact (mul_ne_zero hρ.ne' (mul_ne_zero ha'.ne' hb'.ne')) e

theorem ae_pair : ∀ᵐ p ∂mix β ρ, p.2 ∈ Ioo (0:ℝ) 1 := by
  have h : ∀ᵐ u ∂(mix β ρ).map Prod.snd, u ∈ Ioo (0:ℝ) 1 := by
    rw [snd]
    rw [ae_iff,smul_apply, smul_eq_mul, ae_iff.mp ae_time, mul_zero]
  exact (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp h

theorem ohmic_mass {α ωc : ℝ} (ha : 0 ≤ α) (hc : 0 < ωc) :
    ohmic α ωc univ = ENNReal.ofReal (2*α*ωc) := by
  have hh := neg_lt_zero.mpr (inv_pos.mpr hc)
  rw [ohmic, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hh 0).const_mul (2*α))
      (.of_forall fun x => mul_nonneg (by positivity) (Real.exp_nonneg _)),
    integral_const_mul, integral_exp_mul_Ioi hh, mul_zero, Real.exp_zero]
  congr 1
  field_simp

end Bath
end Ohmic
