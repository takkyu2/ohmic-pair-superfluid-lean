module

public import Ohmic.LevelSeries

/-! All oscillator entries from the binomial recursion. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

def piece (q b p : ℝ) (j n k : ℕ) :=
  if k ≤ n then (j.choose k : ℝ) * q^k * b^(j-k) * coef p (n-k) else 0

theorem piece_step (q b p : ℝ) (j n k : ℕ) :
    piece q b p (j+1) (n+1) (k+1) =
      b * piece q b p j (n+1) (k+1) + q * piece q b p j n k := by
  by_cases h : k ≤ n
  · simp only [piece, Nat.succ_le_succ_iff,h,ite_true,Nat.add_sub_add_right,
      Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    by_cases hj : k < j
    · rw [show j-k = j-(k+1)+1 by omega,pow_succ b]
      ring
    rw [Nat.choose_eq_zero_of_lt (by omega : j < k+1),Nat.cast_zero]
    ring
  simp [piece,h]

theorem piece_sum (q b p : ℝ) (j n : ℕ) :
    (∑ k ∈ Finset.range (j+2), piece q b p (j+1) (n+1) k) =
    b * (∑ k ∈ Finset.range (j+1), piece q b p j (n+1) k) +
    q * (∑ k ∈ Finset.range (j+1), piece q b p j n k) := by
  have hz : piece q b p (j+1) (n+1) 0 = b * piece q b p j (n+1) 0 := by
    simp [piece,pow_succ]; ring
  have he : piece q b p j (n+1) (j+1) = 0 := by simp [piece]
  rw [Finset.sum_range_succ',hz,show (∑ k ∈ Finset.range (j+1), piece q b p j (n+1) k) =
    (∑ k ∈ Finset.range (j+1), piece q b p j (n+1) (k+1)) + piece q b p j (n+1) 0 by
      rw [← Finset.sum_range_succ',Finset.sum_range_succ _ (j+1),he,add_zero]]
  simp only [piece_step,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem entries {a t : ℝ} {r : ℝ → ℝ} (j n : ℕ) :
    column a r t j n = exp (scalar a r t) *
      ∑ k ∈ Finset.range (j+1), piece (heat a t) (start a r t) (past a r t) j n k := by
  induction j generalizing n with
  | zero => simp [piece,column]
  | succ j ih =>
    change liftStep _ _ (column a r t j) n = _
    cases n with
    | zero =>
      rw [liftStep,prev,ih,Finset.sum_range_succ',Finset.sum_range_succ']
      simp [piece,pow_succ]
      ring
    | succ n =>
      rw [liftStep,prev,ih,ih,piece_sum]
      ring

end Ohmic.Level
