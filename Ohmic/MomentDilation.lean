module

public import Ohmic.InverseMoment

/-! Dilation and a cutoff-independent integrable envelope at the exact power. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Laplace

open Classical

open Real

variable {b d t : ℝ}

theorem R_dilate (d : ℝ) (ht : 0 ≤ t) : R d t = R (d * (1+t)) 0 := by
  let f (x : ℝ) := decay 0 x / x
  have h : 0 < 1+t := by positivity
  have e (x : ℝ) : decay t x / x = (1+t) * f ((1+t)*x) := by
    rw [show decay t x = decay 0 ((1+t)*x) by unfold decay; congr 1; ring,show
      f ((1+t)*x) = decay 0 ((1+t)*x) / ((1+t)*x) from rfl,mul_div_assoc', mul_div_mul_left _ _ h.ne']
  rw [R]
  simp only [e]
  rw [integral_const_mul,integral_comp_mul_left_Ioi f d h,smul_eq_mul,
    mul_inv_cancel_left₀ h.ne', mul_comm (1+t)]
  rfl

theorem G_short (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t) :
    G b d t ≤ weight b (t/(1+b)) := by
  let r := t/(1+b)
  have hr : 0 ≤ r := by unfold r; positivity
  have he : t = (1+b)*r := (mul_div_cancel₀ _ (by positivity : 1+b ≠ 0)).symm
  have hx : r ≤ t := by nlinarith [mul_nonneg hb hr]
  have h := increasing (g:=fun s => -(exp (d*(s-t)) * G b d s)) hx (by
    intro s hs
    have hs' := hr.trans hs.1
    refine ⟨_,((((hasDerivAt_id' s).sub_const t).const_mul d).exp.mul
      (G_deriv hd hs' b)).neg,?_⟩
    simp only [mul_one]
    linarith only [mul_le_mul_of_nonneg_left (G_gap hb hd hs') (exp_pos (d*(s-t))).le])
  change -(exp (d*(r-t)) * G b d r) ≤ -(exp (d*(t-t)) * G b d t) at h
  rw [neg_le_neg_iff,sub_self, mul_zero,exp_zero,one_mul,
    show d*(r-t) = -(b*d*r) by linear_combination -d*he] at h
  exact h.trans (G_weight hb hd hr)

theorem G_majorant (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t) :
    G b d t ≤ exp (b*log (1+b)) * weight b t := by
  apply (G_short hb hd ht).trans
  have h := log_le_log (by positivity : 0 < 1+t)
    (show 1+t ≤ (1+b)*(1+t/(1+b)) by
      rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : 1+b ≠ 0)]; linarith)
  rw [log_mul (by positivity) (by positivity)] at h
  rw [weight,weight,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hb]

theorem loss_at_zero (ht : 0 ≤ t) :
    Tendsto (fun d => loss d t) (𝓝[>] 0) (𝓝 (log (1+t))) := by
  have h : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hw := (h.mul_const t).const_sub (log (1+t))
  rw [zero_mul,sub_zero] at hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact loss_lower (mem_Ioi.mp hd).le ht
  filter_upwards [self_mem_nhdsWithin] with d hd
  refine le_trans ?_ (loss_all ht).le
  unfold loss
  refine setIntegral_mono_set (loss_int le_rfl ht) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx' := (mem_Ioi.mp hx).le
    exact div_nonneg (sub_nonneg.mpr (decay_le ht hx')) hx'
  exact Eventually.of_forall fun _ hx => (mem_Ioi.mp hd).trans hx

theorem G_at_zero (hb : 0 < b) (ht : 0 ≤ t) :
    Tendsto (fun d => G b d t) (𝓝[>] 0) (𝓝 (weight b t)) := by
  have hw : Tendsto (fun d : ℝ => (3*d)^b) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    have h' : Tendsto (fun d : ℝ => 3*d) (𝓝[>] 0) (𝓝 0) := by
      have g : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using g.const_mul 3
    simpa only [zero_rpow hb.ne', Function.comp_def] using h.comp h'
  have hq : Tendsto (fun d => q b d) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (.of_forall fun _ => (q_pos ..).le) ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact q_le hb.le hd
  have he := (Real.continuous_exp.tendsto _).comp ((loss_at_zero ht).const_mul b).neg
  simpa only [Function.comp_def,G,transfer,weight,sub_zero] using he.sub hq

end Ohmic.Fock.Laplace
