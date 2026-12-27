module

public import Ohmic.Spectrum
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A logarithmic Laplace integral for the exponential Ohmic density. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

namespace Laplace

open Real

variable {b d s t x : ℝ}

def decay (s x : ℝ) : ℝ := exp (-(1+s)*x)

def tail (d s : ℝ) : ℝ := ∫ x in Ioi d, decay s x

def loss (d s : ℝ) : ℝ := ∫ x in Ioi d, (decay 0 x - decay s x) / x

def R (d s : ℝ) : ℝ := ∫ x in Ioi d, decay s x / x

theorem decay_int (hs : 0 ≤ s) (d : ℝ) : IntegrableOn (decay s) (Ioi d) :=
  integrableOn_exp_mul_Ioi (by linarith : -(1+s) < 0) d

theorem decay_pos (s x : ℝ) : 0 < decay s x := exp_pos _

theorem decay_le (hs : s ≤ t) (hx : 0 ≤ x) : decay t x ≤ decay s x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)

theorem tail_eq (hs : 0 ≤ s) (d : ℝ) : tail d s = decay s d / (1+s) := by
  unfold tail decay
  rw [integral_exp_mul_Ioi (by linarith : -(1+s) < 0)]
  rw [neg_div_neg_eq]

theorem tail_nn (hs : 0 ≤ s) (d : ℝ) : 0 ≤ tail d s := by
  rw [tail_eq hs]
  exact div_nonneg (decay_pos ..).le (by positivity)

theorem diff_le (_hs : 0 ≤ s) (hx : 0 < x) : (decay 0 x - decay s x)/x ≤ s * decay 0 x := by
  have he : decay s x = decay 0 x * exp (-(s*x)) := by
    rw [decay,decay,← exp_add]; congr 1; ring
  rw [he,div_le_iff₀ hx]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(s*x))) (decay_pos 0 x).le]

theorem loss_int (hd : 0 ≤ d) (hs : 0 ≤ s) :
    IntegrableOn (fun x => (decay 0 x - decay s x) / x) (Ioi d) := by
  refine ((decay_int (s := 0) le_rfl d).const_mul s).mono' (by
    unfold decay; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := hd.trans_lt (mem_Ioi.mp hx)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (decay_le hs hx'.le)) hx'.le)]
  exact diff_le hs hx'

theorem R_int (hd : 0 < d) (hs : 0 ≤ s) :
    IntegrableOn (fun x => decay s x / x) (Ioi d) := by
  refine ((decay_int hs d).const_mul d⁻¹).mono' (by unfold decay; apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := hd.trans (mem_Ioi.mp hx)
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (decay_pos ..) hx'),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hd (mem_Ioi.mp hx).le) (decay_pos ..).le

theorem R_nn (hd : 0 < d) (_hs : 0 ≤ s) : 0 ≤ R d s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact div_nonneg (decay_pos ..).le (hd.trans (mem_Ioi.mp hx)).le

theorem R_bound (hd : 0 < d) (hs : 0 ≤ s) : d * R d s ≤ tail d s := by
  rw [R,tail,← integral_const_mul]
  refine integral_mono_ae ((R_int hd hs).const_mul d) (decay_int hs d) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [← mul_div_assoc,div_le_iff₀ (hd.trans (mem_Ioi.mp hx)),mul_comm]
  exact mul_le_mul_of_nonneg_left (mem_Ioi.mp hx).le (decay_pos ..).le

theorem R_loss (hd : 0 < d) (hs : 0 ≤ s) : R d 0 - R d s = loss d s := by
  rw [R,R,← integral_sub (R_int hd le_rfl) (R_int hd hs),loss]
  simp only [sub_div]

@[simp] theorem loss_zero (d : ℝ) : loss d 0 = 0 := by simp [loss]

theorem deriv_loss (hd : 0 ≤ d) (hs : 0 ≤ s) :
    HasDerivAt (loss d) (tail d s) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi d)) (F := fun t x => (decay 0 x - decay t x)/x)
    (F' := decay) (bound := fun x => exp ((-1/2)*x))
    (Ioi_mem_nhds (show -1/2 < s by linarith))
    (.of_forall fun _ => by unfold decay; apply Measurable.aestronglyMeasurable; fun_prop)
    (loss_int hd hs) (by unfold decay; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) d) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro t ht
    rw [norm_eq_abs,abs_of_pos (decay_pos ..)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
      have := mem_Ioi.mp ht; linarith) (hd.trans (mem_Ioi.mp hx).le))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro t _
    have h := hd.trans_lt (mem_Ioi.mp hx)
    have he := ((((hasDerivAt_id' t).const_add (1:ℝ)).neg.mul_const x).exp)
    convert (he.const_sub (decay 0 x)).div_const x using 1
    · rfl
    simp only [decay,Pi.neg_apply]
    field_simp

theorem below {g φ : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hφ : ContinuousOn φ (Icc a c))
    (h : ∀ s ∈ Icc a c, ∃ z, HasDerivAt g z s ∧ φ s ≤ z) :
    (∫ s in a..c, φ s) ≤ g c - g a := by
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := deriv g) hac
    (fun s hs => (h s hs).choose_spec.1.continuousAt.continuousWithinAt) ?_
    (hφ.integrableOn_Icc) ?_
  · intro s hs
    obtain ⟨z,hz,-⟩ := h s (Ioo_subset_Icc_self hs)
    rw [hz.deriv]
    exact hz.hasDerivWithinAt
  · intro s hs
    obtain ⟨z,hz,hφ'⟩ := h s (Ioo_subset_Icc_self hs)
    rwa [hz.deriv]

theorem increasing {g : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (h : ∀ s ∈ Icc a c, ∃ z, HasDerivAt g z s ∧ 0 ≤ z) : g a ≤ g c := by
  have he := below (φ := fun _ => 0) hac continuousOn_const h
  simpa using he

theorem log_deriv (hs : 0 ≤ s) :
    HasDerivAt (fun t => log (1+t)) (1/(1+s)) s := by
  simpa only [one_div] using ((hasDerivAt_id' s).const_add (1:ℝ)).log (by positivity)

theorem loss_lower (hd : 0 ≤ d) (hs : 0 ≤ s) :
    log (1+s) - d*s ≤ loss d s := by
  have h := increasing (g := fun t => loss d t - (log (1+t) - d*t)) hs (by
    intro t ht
    refine ⟨_, (deriv_loss hd ht.1).sub ((log_deriv ht.1).sub
      ((hasDerivAt_id' t).const_mul d)), ?_⟩
    rw [tail_eq ht.1,decay,mul_one]
    have ht' : 0 < 1+t := by linarith [ht.1]
    field_simp
    linarith [add_one_le_exp (-((1+t)*d))])
  simpa using h

theorem loss_all (hs : 0 ≤ s) : loss 0 s = log (1+s) := by
  have h := increasing (g := fun t => log (1+t) - loss 0 t) hs (by
    intro t ht
    refine ⟨_, (log_deriv ht.1).sub (deriv_loss le_rfl ht.1), ?_⟩
    simp [tail_eq ht.1,decay])
  exact le_antisymm (by simpa using h) (by simpa using loss_lower (d := 0) le_rfl hs)

end Laplace

end Fock
end Ohmic
