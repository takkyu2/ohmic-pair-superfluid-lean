module

public import Ohmic.LevelGrowth
public import Ohmic.LevelUnique

/-! Existence in the class of bounded columns, with no truncation in the mode occupation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

theorem growth.bounded {x : ℝ → ℕ → ℝ} (h : growth x) : bounded x := by
  obtain ⟨A,R,hA,hR,h⟩ := h
  let f (n : ℕ) := A^2 * ((R^2)^n/(n.factorial:ℝ))
  have hs : Summable f := (Real.summable_pow_div_factorial (R^2)).mul_left _
  refine ⟨∑' i, f i,fun t ht n => le_trans ?_
    (hs.sum_le_tsum (Finset.range n) (fun i _ => by unfold f; positivity))⟩
  apply Finset.sum_le_sum
  intro i _
  have he := pow_le_pow_left₀ (by positivity) (h t ht i) 2
  rw [mul_pow,sq_abs,mul_pow,← pow_mul,mul_comm i, pow_mul] at he
  unfold weight f
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he]

theorem initial (a : ℝ) (r : ℝ → ℝ) (j n : ℕ) :
    column a r 0 j n = if n = j then 1 else 0 := by
  induction j generalizing n with
  | zero =>
    cases n <;> simp [column,scalar,coef,past]
  | succ j ih =>
    cases n <;> simp [column,liftStep,prev,heat,start,ih]

theorem solution (a : ℝ) (hr : BM r) : solves a r (column a r) := fun j =>
  ⟨evolved a hr j,(column_growth a hr j).bounded,initial a r j⟩

end Ohmic.Level
