module

public import Ohmic.LevelLadder

/-! The last row is the only boundary term in the finite-level energy inequality. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

def weight (x : ℕ → ℝ) (n : ℕ) := (n.factorial:ℝ) * x n ^ 2

def mass (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, weight x i

def work (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (i.factorial:ℝ) * x i * square r x i

def edge (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  (n.factorial:ℝ) * (r*x n) * (r*x n + (n+1:ℝ)*x (n+1))

theorem edge_le (r : ℝ) (x : ℕ → ℝ) (n : ℕ) : edge r x n ≤ work r x (n+1) := by
  induction n with
  | zero => simp [edge,work,square,prev]; linarith
  | succ n ih =>
    have hh : edge r x (n+1) + (n.factorial:ℝ) * (r*x n + (n+1:ℝ)*x (n+1))^2 =
        edge r x n + ((n+1).factorial:ℝ) * x (n+1) * square r x (n+1) := by
      simp only [edge,square,prev,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      ring
    unfold work at ih ⊢
    rw [Finset.sum_range_succ]
    linarith only [ih,hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n.factorial)
      (sq_nonneg (r*x n + (n+1:ℝ)*x (n+1)))]

theorem work_bound (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    -(n+1:ℝ)*weight x (n+1) ≤ work r x (n+1) := by
  refine le_trans ?_ (edge_le r x n)
  simp only [edge,weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hp : 0 ≤ (n.factorial:ℝ) := by positivity
  linarith only [mul_nonneg hp (sq_nonneg (r*x n + (n+1:ℝ)*x (n+1))),
    mul_nonneg hp (sq_nonneg (r*x n)),mul_nonneg hp (sq_nonneg ((n+1:ℝ)*x (n+1)))]

theorem weight_nn (x : ℕ → ℝ) (i : ℕ) : 0 ≤ weight x i := by unfold weight; positivity

theorem increasing (x : ℕ → ℝ) : Monotone (mass x) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => weight_nn x i)

end Ohmic.Level
