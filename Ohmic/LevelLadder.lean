module

public import Ohmic.LevelSource

/-! In the monomial basis multiplication and differentiation are the two ladders. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

def prev (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m+1 => x m

/-- The completed square (X+r)(∂+r) in the monomial basis 1,X,X²,…. -/
def square (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  (n+r^2)*x n + r*((n+1:ℝ)*x (n+1) + prev x n)
def driven (a : ℝ) (r : ℝ → ℝ) (x : ℝ → ℕ → ℝ) :=
  ∀ n, Evol (fun t => x t n) (fun t => -a * square (r t) (x t) n)

def liftStep (b q : ℝ) (x : ℕ → ℝ) (n : ℕ) := b * x n + q * prev x n

theorem commuting (r b q : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    square r (liftStep b q x) n =
      liftStep b q (square r x) n + q * (prev x n + r * x n) := by
  cases n <;> simp only [square,liftStep,prev,Nat.cast_zero,Nat.cast_succ] <;> ring

theorem driven.raise {x : ℝ → ℕ → ℝ} (h : driven a r x) (hr : BM r) :
    driven a r (fun t => liftStep (start a r t) (heat a t) (x t)) := by
  intro n
  have hp : Evol (fun t => prev (x t) n) (fun t => -a*prev (square (r t) (x t)) n) := by
    cases n with
    | zero => simpa only [prev,mul_zero] using Evol.const 0
    | succ m => exact h m
  apply (((start_evol a hr).mul (h n)).add ((heat_evol a).mul hp)).change
  intro t _
  rw [commuting]
  unfold liftStep
  ring

end Ohmic.Level
