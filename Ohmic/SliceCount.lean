module

public import Ohmic.SliceAssign

/-! Factorial normalization for a finite clock with one slot per time cell. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {k : ℕ}

def sampled (F : (I → Option E) → ℝ) (q : Listing I E k) :=
  if distinct q then F (assign q) else 0

theorem group (x : I → Option E) (r : ℝ) (k : ℕ) (F : (I → Option E) → ℝ) :
    ∑ q : Listing I E k, (if distinct q ∧ assign q = x then r^k / k.factorial * F x else 0) =
      if (slots x).card = k then r^((slots x).card)*F x else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,multiplicity]
  by_cases h : (slots x).card = k
  · simp [h]
    field_simp
  simp [h]

theorem series (r : ℝ) (F : (I → Option E) → ℝ) :
    HasSum (fun k : ℕ => r^k / k.factorial * ∑ q : Listing I E k, sampled F q)
      (∑ x, r^((slots x).card) * F x) := by
  have he (k) : r^k / k.factorial * ∑ q : Listing I E k, sampled F q =
        ∑ x, if (slots x).card = k then r^((slots x).card) * F x else 0 := by
    simp only [← group _ r k F]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : distinct q <;> simp [sampled,h]
  simp only [he]
  exact hasSum_sum fun x _ => hasSum_ite_eq' _ _

def zip (k : ℕ) : (Fin k → E) × (Fin k → I) ≃ Listing I E k where
  toFun p i := (p.2 i,p.1 i)
  invFun q := (fun i => (q i).2, fun i => (q i).1)
  left_inv _ := rfl
  right_inv _ := rfl

end Ohmic.Slice
