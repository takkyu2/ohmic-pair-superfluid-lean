module

public import Ohmic.LevelSeries

/-! Time-ordered integrals as measurable triangles in the clock square. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Bath

abbrev times := unitTime.prod unitTime

def triangle (f g : ℝ → ℝ) (p : ℝ × ℝ) := if p.2 < p.1 then f p.1*g p.2 else 0

theorem time_integral (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t, f t ∂unitTime := by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  rfl

theorem time_int {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    Integrable f unitTime :=
  h.1.mono_set Ioo_subset_Ioc_self

theorem triangle_section (f g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ y, triangle f g (x,y) ∂unitTime) = f x * ∫ y in (0:ℝ)..x, g y := by
  have he : (fun y => triangle f g (x,y)) = (Iio x).indicator (fun y => f x*g y) := by
    funext y
    simp [triangle,Set.indicator]
  have he' : Ioo (0:ℝ) 1 ∩ Iio x = Ioo 0 x := by
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hx.2⟩,h.2⟩⟩
  rw [he,integral_indicator measurableSet_Iio,unitTime,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,he',integral_const_mul,intervalIntegral.integral_of_le hx.1.le,
    integral_Ioc_eq_integral_Ioo]

variable {f g : ℝ → ℝ}

theorem triangle_int (hf : Integrable f unitTime) (hg : Integrable g unitTime) :
    Integrable (triangle f g) times := by
  have h : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  exact (hf.mul_prod hg).indicator h

theorem triangle_formula (hf : Integrable f unitTime) (hg : Integrable g unitTime) :
    (∫ p, triangle f g p ∂times) =
      ∫ t, f t * (∫ s in (0:ℝ)..t, g s) ∂unitTime := by
  rw [integral_prod _ (triangle_int hf hg)]
  apply integral_congr_ae
  filter_upwards [ae_time] with t ht
  exact triangle_section f g ht

theorem times_ne : ∀ᵐ p ∂times, p.1 ≠ p.2 := by
  rw [ae_iff]
  have hs : MeasurableSet {p : ℝ × ℝ | ¬p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl.compl
  rw [times, Measure.prod_apply hs]
  have hz (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬p.1 ≠ p.2} = {x} := by
    ext; simp [eq_comm]
  simp only [hz,unitTime,measure_singleton,lintegral_zero]

end Ohmic.Level
