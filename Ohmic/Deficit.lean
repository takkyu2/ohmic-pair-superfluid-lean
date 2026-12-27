module

public import Ohmic.PowerLaw
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pointwise bounds on the return kernel with the displaced vacuum removed. -/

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

def q (b d : ℝ) := exp (-(b * R d 0))

def transfer (b d t : ℝ) := exp (-(b * loss d t))

def G (b d t : ℝ) := transfer b d t - q b d

def damp (b d t : ℝ) := exp (-(b*d*t))

theorem q_pos (b d : ℝ) : 0 < q b d := exp_pos _

theorem q_le (hb : 0 ≤ b) (hd : 0 < d) : q b d ≤ (3*d)^b := by
  have h1 : 0 ≤ d⁻¹ := (inv_pos.mpr hd).le
  have h := loss_lower hd.le h1
  rw [mul_inv_cancel₀ hd.ne',← R_loss hd h1] at h
  have ht := log_le_log (inv_pos.mpr hd) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  rw [log_inv] at ht
  have he := log_le_log (exp_pos 1) exp_one_lt_three.le
  rw [log_exp] at he
  rw [q,rpow_def_of_pos (by positivity),exp_le_exp,log_mul (by norm_num) hd.ne',
    mul_comm (log _ + _)]
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith [R_nn hd h1]) hb

theorem q_double (b d : ℝ) : q (2*b) d = q b d ^ 2 := by
  rw [q,q,sq,← exp_add]; congr 1; ring

theorem q_le_one (hb : 0 ≤ b) (hd : 0 < d) : q b d ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb (R_nn hd le_rfl)))

theorem transfer_pos (b d t : ℝ) : 0 < transfer b d t := exp_pos _

theorem G_eq (hd : 0 < d) (ht : 0 ≤ t) (b : ℝ) :
    G b d t = q b d * (exp (b * R d t) - 1) := by
  rw [G,transfer,← R_loss hd ht,q,mul_sub (exp _),mul_one,← exp_add]
  congr 2
  ring

theorem G_nn (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t) : 0 ≤ G b d t := by
  rw [G_eq hd ht]
  exact mul_nonneg (q_pos ..).le (sub_nonneg.mpr (one_le_exp (mul_nonneg hb (R_nn hd ht))))

theorem G_deriv (hd : 0 < d) (ht : 0 ≤ t) (b : ℝ) :
    HasDerivAt (G b d) (-(b * tail d t * transfer b d t)) t := by
  convert (((deriv_loss hd.le ht).const_mul b).neg.exp).sub_const (q b d) using 1
  · rfl
  change -(b * tail d t * transfer b d t) = transfer b d t * _
  ring

theorem G_cont (b : ℝ) (hd : 0 < d) : ContinuousOn (G b d) (Ici 0) :=
  fun _ ht => (G_deriv hd ht b).continuousAt.continuousWithinAt

theorem G_gap (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t) :
    d * G b d t ≤ b * tail d t * transfer b d t := by
  have he : q b d = transfer b d t * exp (-(b * R d t)) := by
    rw [transfer, q, ← R_loss hd ht,← exp_add]
    congr 1;ring
  rw [G,he]
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(b * R d t)))
    (mul_nonneg hd.le (transfer_pos b d t).le)
  have h2 := mul_le_mul_of_nonneg_left (R_bound hd ht) (mul_nonneg hb (transfer_pos b d t).le)
  linarith

theorem damp_deriv (b d t : ℝ) :
    HasDerivAt (damp b d) (-(b*d*damp b d t)) t := by
  convert (((hasDerivAt_id' t).const_mul (b*d)).neg.exp) using 1
  · rfl
  simp only [damp,Pi.neg_apply]; ring

theorem G_weight (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t) :
    damp b d t * G b d t ≤ weight b t := by
  have hg : G b d t ≤ transfer b d t := sub_le_self _ (q_pos ..).le
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [transfer,weight,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (loss_lower hd.le ht) hb]

end Laplace

end Fock
end Ohmic
