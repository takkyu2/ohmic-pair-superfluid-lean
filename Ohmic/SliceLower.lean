module

public import Ohmic.SliceHermitian

/-! A lower bound on every dyadic diagonal by repeated Hermitian squaring. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

theorem square {α : Type} [Fintype α] [DecidableEq α] {A : Matrix α α ℂ}
    (h : A.IsHermitian) (m : α) :
    (A m m).re^2 ≤ ((A*A) m m).re := by
  rw [Matrix.mul_apply,Complex.re_sum]
  have e (z : α) : (A m z * A z m).re = Complex.normSq (A m z) := by
    conv_lhs => rhs; rhs; rw [← h.apply z m]
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  simp only [e]
  apply le_trans _ (single_le_sum (fun i _ => Complex.normSq_nonneg (A m i)) (mem_univ m))
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg (A m m).im]

theorem raise (ht : ∀ e, D.t e.swap = D.t e) (ha : ∀ e, D.a e.swap = -D.a e) (n : ℕ) (m : State V M)
    (k : ℕ) : Real.exp (-(D.β * D.U m / n))^(2^k) ≤ ((step D n ^ (2^k)) m m).re := by
  induction k with
  | zero => simp only [pow_zero,pow_one,diagonal,Complex.ofReal_re,le_refl]
  | succ k ih =>
    rw [pow_succ (2:ℕ) k,pow_mul,pow_mul,show (step D n ^ (2^k))^2 =
      step D n ^ (2^k) * step D n ^ (2^k) from sq _]
    exact le_trans (pow_le_pow_left₀ (by positivity) ih 2)
      (square ((hermitian D ht ha n).pow _) m)

theorem clock_lower (ht : ∀ e, D.t e.swap = D.t e) (ha : ∀ e, D.a e.swap = -D.a e) (m : State V M) (k : ℕ) :
    Real.exp (-(D.β * D.U m)) ≤ ((step D (2^k) ^ (2^k)) m m).re := by
  refine le_trans (le_of_eq ?_) (raise D ht ha (2^k) m k)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

end Ohmic.Slice
