module

public import Ohmic.Coefficient

/-! A quantitative approximation of the exponential uniform in angle. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {z a v : ℝ}

theorem power_close (hn : 0 ≤ v) (hu : v ≤ 1) (hl : 1-a ≤ v) (ha : 0 ≤ a) (n : ℕ) :
    1-n*a ≤ v^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_add_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hn)
    nlinarith only [hl,mul_le_mul_of_nonneg_left hu (mul_nonneg (Nat.cast_nonneg n) ha)]

theorem exp_close {B : ℕ} (hb : 0 < (B:ℝ)) (hz : 0 ≤ z) :
    |Real.exp z - (1+z/B)^B| ≤ Real.exp z * (z^2/B) := by
  let x := z/B
  let y := (1+x)*Real.exp (-x)
  have h₀ : 0 ≤ x := div_nonneg hz hb.le
  have hn : 0 ≤ y := by unfold y; positivity
  have hu : y ≤ 1 := by
    unfold y
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _),add_comm]
    exact Real.add_one_le_exp _
  have hl : 1 - x^2 ≤ y := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x))
      (show 0 ≤ 1+x by positivity)]
  have he : Real.exp z * y^B = (1+z/B)^B := by
    unfold y x
    rw [mul_pow,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add,mul_neg,
      mul_div_cancel₀ _ hb.ne',add_neg_cancel,Real.exp_zero,mul_one]
  have hh : 1 - y^B ≤ z^2/B := by
    have h := power_close hn hu hl (sq_nonneg x) B
    rw [← show B*x^2 = z^2/B by unfold x; field_simp]
    linarith only [h]
  rw [← he,abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ hn hu)))]
  linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos z).le]

end Clock

end Phase
end Ohmic
