module

public import Ohmic.LevelLadder

/-! The column with vacuum initial data and its differential equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

def coef (p : ℝ) (n : ℕ) := p^n / (n.factorial : ℝ)

theorem lower (p : ℝ) (n : ℕ) : (n+1:ℝ) * coef p (n+1) = p * coef p n := by
  simp only [coef,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem upper (p : ℝ) (n : ℕ) : p * prev (coef p) n = n * coef p n := by
  cases n with
  | zero => simp [prev]
  | succ m => simp only [prev,Nat.cast_succ,lower]

theorem coef_evol {p q : ℝ → ℝ} (h : Evol p q) (n : ℕ) :
    Evol (fun t => coef (p t) n) (fun t => q t * prev (coef (p t)) n) := by
  induction n with
  | zero => simpa [coef,prev] using Evol.const 1
  | succ n ih =>
    have hc : (fun t => coef (p t) (n+1)) =
        fun t => ((n+1:ℝ)⁻¹) * (p t * coef (p t) n) := by
      funext t
      rw [← lower,inv_mul_cancel_left₀ (by positivity)]
    rw [hc]
    apply ((h.mul ih).scale ((n+1:ℝ)⁻¹)).change
    intro t _
    rw [← div_eq_inv_mul,div_eq_iff (by positivity),prev]
    linear_combination q t * upper (p t) n

def column (a : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => exp (scalar a r t) * coef (past a r t) n
  | j+1 => liftStep (start a r t) (heat a t) (column a r t j)

theorem evolved (a : ℝ) (hr : BM r) (j : ℕ) :
    driven a r (fun t => column a r t j) := by
  induction j with
  | succ j ih => exact ih.raise hr
  | zero =>
    intro n
    apply ((scalar_evol a hr).exponential.mul (coef_evol (past_evol a hr) n)).change
    intro t _
    have hv : prev (column a r t 0) n =
        exp (scalar a r t) * prev (coef (past a r t)) n := by
      cases n <;> simp [prev,column]
    rw [square,hv]
    simp only [column]
    linear_combination -a * exp (scalar a r t) * upper (past a r t) n +
      a * exp (scalar a r t) * r t * lower (past a r t) n

end Ohmic.Level
