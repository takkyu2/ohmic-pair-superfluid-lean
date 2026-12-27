module

public import Ohmic.Spectrum
public import Ohmic.Crowd

/-! Pointwise envelopes for the full positive-frequency Ohmic kernel on the unit time circle. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open MeasureTheory Real
open Set (Ioi Icc)

def response (w s t a : ℝ) := w⁻¹ * Real.exp (-(w⁻¹)*a) * Bath.kernel a s t

/-- Normalize the continuum mixture by the reorganization energy.
The spectral variable a runs over the entire positive half-axis. -/
def profile (w s t : ℝ) := ∫ a in Ioi (0:ℝ), response w s t a

theorem oscillator_bound {a s t : ℝ} (ha : 0 < a) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    exp (-a) ≤ Bath.kernel a s t ∧ Bath.kernel a s t ≤ exp a := by
  have h₁ : 0 < 1 - exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h₂ : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [ht.1,hs.2]⟩
  have he (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      exp (-a) ≤ exp (-a*y) ∧ exp (-a*y) ≤ 1 := by
    rw [exp_le_exp,exp_le_one_iff]
    constructor
    · nlinarith [hy.2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.1
  have hb := he _ ⟨abs_nonneg (s-t),h₂⟩
  have hc := he (1 - |s-t|) ⟨by linarith,by linarith [abs_nonneg (s-t)]⟩
  have hm : 1 - exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have hn : a ≤ exp a * (1 - exp (-a)) := by
    rw [mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero]
    linarith [Real.add_one_le_exp a]
  rw [Bath.kernel,Bath.norm_formula ha,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity),Bath.wave]
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hm (exp_pos (-a)).le,
      mul_le_mul_of_nonneg_right (add_le_add hb.1 hc.1) ha.le]
  rw [← mul_div_assoc,le_div_iff₀ ha]
  linarith only [hn,mul_le_mul_of_nonneg_right (add_le_add hb.2 hc.2) ha.le]

variable {w s t : ℝ}

theorem response_meas (w s t : ℝ) : Measurable (response w s t) := by
  have hm := Bath.norm_meas
  unfold response Bath.kernel Bath.wave
  fun_prop

theorem envelopes (hw : 0 < w) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ a ∂(volume.restrict (Ioi (0:ℝ))),
      w⁻¹ * exp ((-(w⁻¹)-1)*a) ≤ response w s t a ∧
      response w s t a ≤ w⁻¹ * exp ((-(w⁻¹)+1)*a) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have he := oscillator_bound ha hs ht
  rw [response,sub_mul,add_mul,one_mul,sub_eq_add_neg,exp_add,exp_add,← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left he.1 (by positivity),
    mul_le_mul_of_nonneg_left he.2 (by positivity)⟩

theorem upperRate (hw : 0 < w) (hw' : w < 1) : -(w⁻¹) + 1 < 0 := by
  have : 1 < w⁻¹ := (one_lt_inv₀ hw).mpr hw'
  linarith

theorem response_int (hw : 0 < w) (hw' : w < 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : IntegrableOn (response w s t) (Ioi (0:ℝ)) := by
  have h := (integrableOn_exp_mul_Ioi (upperRate hw hw') 0).const_mul (w⁻¹)
  refine h.mono' (response_meas w s t).aestronglyMeasurable ?_
  filter_upwards [envelopes hw hs ht] with a ha
  rw [Real.norm_of_nonneg (le_trans (by positivity) ha.1)]
  exact ha.2

theorem profile_bound (hw : 0 < w) (hw' : w < 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    1/(1+w) ≤ profile w s t ∧ profile w s t ≤ 1/(1-w) := by
  have hn : -(w⁻¹)-1 < 0 := by have := inv_pos.mpr hw; linarith
  have hu := upperRate hw hw'
  have h₁ := (integrableOn_exp_mul_Ioi hn 0).const_mul (w⁻¹)
  have h₂ := (integrableOn_exp_mul_Ioi hu 0).const_mul (w⁻¹)
  have h := response_int hw hw' hs ht
  have he := envelopes hw hs ht
  constructor
  · refine le_trans (le_of_eq ?_) (integral_mono_ae h₁ h (he.mono fun _ hx => hx.1))
    rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,Real.exp_zero]
    field_simp [show -1-w ≠ 0 by linarith]
    ring
  refine le_trans (integral_mono_ae h h₂ (he.mono fun _ hx => hx.2)) (le_of_eq ?_)
  rw [integral_const_mul,integral_exp_mul_Ioi hu,mul_zero,Real.exp_zero]
  have := sub_pos.mpr hw'
  field_simp [show -1+w ≠ 0 by linarith]
  ring

theorem profile_reflect (w s t : ℝ) : profile w (1-s) (1-t) = profile w s t := by
  simp only [profile,response,Bath.kernel,show 1-s-(1-t) = t-s by ring,abs_sub_comm t s]

theorem profile_exchange (w s t : ℝ) : profile w s t = profile w t s := by
  simp only [profile,response,Bath.kernel_symm _ s t]

end Clock

end Phase
end Ohmic
