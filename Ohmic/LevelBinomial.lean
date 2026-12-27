module

public import Ohmic.LevelSolution

/-! Exact diagonal coefficients of a driven oscillator, before summing the trace. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical



open Real

variable {a t : ℝ} {r : ℝ → ℝ}

def block (q b p : ℝ) (d j i : ℕ) :=
  (j.choose i : ℝ) * q^(j-i) * b^i * coef p (d+i)

theorem block_step (q b p : ℝ) (d j i : ℕ) :
    block q b p d (j+1) (i+1) =
      b * block q b p (d+1) j i + q * block q b p d j (i+1) := by
  unfold block
  rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,pow_succ,
    show d+(i+1) = d+1+i by omega]
  by_cases h : i < j
  · rw [show j-i = j-(i+1)+1 by omega,pow_succ]
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : j < i+1),Nat.cast_zero]
  ring

theorem block_sum (q b p : ℝ) (d j : ℕ) :
    (∑ i ∈ Finset.range (j+2), block q b p d (j+1) i) =
      b * (∑ i ∈ Finset.range (j+1), block q b p (d+1) j i) +
      q * (∑ i ∈ Finset.range (j+1), block q b p d j i) := by
  have hz : block q b p d (j+1) 0 = q * block q b p d j 0 := by simp [block,pow_succ]; ring
  have he : block q b p d j (j+1) = 0 := by simp [block]
  rw [Finset.sum_range_succ',hz,show (∑ i ∈ Finset.range (j+1), block q b p d j i) =
    (∑ i ∈ Finset.range (j+1), block q b p d j (i+1)) + block q b p d j 0 by
      rw [← Finset.sum_range_succ',Finset.sum_range_succ _ (j+1),he,add_zero]]
  simp only [block_step,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem expansion (j d : ℕ) :
    column a r t j (j+d) = exp (scalar a r t) *
      ∑ i ∈ Finset.range (j+1), block (heat a t) (start a r t) (past a r t) d j i := by
  induction j generalizing d with
  | zero => simp [column,block]
  | succ j ih =>
    change liftStep _ _ (column a r t j) (j+1+d) = _
    rw [liftStep,show j+1+d = (j+d)+1 by omega,prev,add_assoc j d 1,ih,ih,block_sum]
    ring

def term (q z : ℝ) (j i : ℕ) := (j.choose i : ℝ) * q^(j-i) * coef z i

theorem diagonal (j : ℕ) :
    column a r t j j = exp (scalar a r t) *
      ∑ i ∈ Finset.range (j+1), term (heat a t) (start a r t * past a r t) j i := by
  rw [show column a r t j j = _ from expansion (a:=a) (r:=r) (t:=t) j 0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,block,coef,mul_pow,zero_add]
  ring

end Ohmic.Level
