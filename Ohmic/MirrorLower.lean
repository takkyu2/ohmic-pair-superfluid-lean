module

public import Ohmic.MirrorSquare

/-! A positive diagonal weight survives all dyadic time subdivisions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

variable {X V S : Type} {k n : ℕ}

variable [Fintype X] [Fintype V] [Fintype S] [DecidableEq S]
variable (T : X → Mat S) (K : V → ℝ → ℝ) (Q : V → X → ℝ) (d : X → ℝ)

theorem first (h : Good n K) (m : S) (p : X) (hc : ∀ c, 0 ≤ (T c m m).re) :
    Real.exp (d p) * (T p m m).re ≤ diagonal T K Q d 1 m := by
  rw [diagonal,list_one]
  refine le_trans ?_ (single_le_sum (fun a _ => mul_nonneg (Real.exp_nonneg _)
    (show 0 ≤ (product T (fun _ : Fin 1 => a) m m).re from by simpa [product] using hc a))
    (mem_univ p))
  have hp : 0 ≤ ∑ v, K v 0 * Q v p * Q v p := by
    exact sum_nonneg fun v _ => by
      rw [mul_assoc,← sq]
      exact mul_nonneg (h.1 v) (sq_nonneg _)
  simp only [field,gap,Fin.sum_univ_one,sub_self,abs_zero,product,List.ofFn_succ,
    List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_add_of_nonneg_right hp)) (hc p)

theorem lower (ht : ∀ c, (T c).IsHermitian) (h : Good n K) (m : S) (p : X)
    (hc : ∀ c, 0 ≤ (T c m m).re) (q : ℕ) (hq : 2^q ≤ n) :
    (Real.exp (d p) * (T p m m).re)^(2^q) ≤ diagonal T K Q d (2^q) m := by
  induction q with
  | zero => simpa using first T K Q d h m p hc
  | succ q ih =>
    rw [pow_succ, Nat.mul_two] at hq
    rw [pow_succ (2:ℕ) q,pow_mul,Nat.mul_two]
    exact (pow_le_pow_left₀
      (pow_nonneg (mul_nonneg (Real.exp_nonneg _) (hc p)) _) (ih (by omega)) 2).trans
      (doubled T K Q d ht h hq m)

end Ohmic.Mirror
