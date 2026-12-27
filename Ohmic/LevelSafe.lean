module

public import Ohmic.LevelBalance

/-! Uniform bounds on each binomial contribution by a damped geometric weight. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

def total (q b : ℝ) := 1/(1-q) * exp (b^2/(1-q))

variable {q d : ℝ}

theorem total_pos (hq : q < 1) (b : ℝ) : 0 < total q b :=
  mul_pos (one_div_pos.mpr (sub_pos.mpr hq)) (exp_pos _)

theorem term_nn (hn : 0 ≤ q) (b : ℝ) (j i : ℕ) : 0 ≤ term q (b^2) j i := by
  unfold term coef
  positivity

theorem term_le (hn : 0 ≤ q) (hq : q < 1) (b : ℝ) (j i : ℕ) :
    term q (b^2) j i ≤ total q b := by
  have hu : |q| < 1 := by rwa [abs_of_nonneg hn]
  have hs := joint hu hn (b^2)
  rw [total,← hs.tsum_eq]
  exact hs.summable.le_tsum (i,j) (fun p _ => term_nn hn b p.2 p.1)

theorem majorant (hd : 0 < d) (hn : 0 ≤ q) (hq : q < 1) (b p : ℝ) (j n k : ℕ) :
    |factor j n * piece (d^2*q) b p j n k| ≤
      d^j * d^n * √(total q (b/d) * total q (p/d)) := by
  have h₀ := total_pos hq (b/d)
  have h₁ := total_pos hq (p/d)
  by_cases hj : k ≤ j
  · by_cases ht : k ≤ n
    · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,piece_sq _ _ _ hj ht,shifted q b hd hj,shifted q p hd ht,
        mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (term_le hn hq _ _ _) (term_le hn hq _ _ _)
        (term_nn hn _ _ _) h₀.le) (by positivity)
    simp only [piece,ht,ite_false,mul_zero,abs_zero]
    positivity
  have he : piece (d^2*q) b p j n k = 0 := by
    simp [piece,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
  rw [he,mul_zero,abs_zero]
  positivity

end Ohmic.Level
