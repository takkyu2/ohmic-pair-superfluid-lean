module

public import Ohmic.Enumerate

/-! Dyson sum over arbitrarily many labelled hops agrees with the finite assignment sum. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {I : Type} [Fintype I] [DecidableEq I]

theorem count_assign (x : I → Slot) (k : ℕ) :
    ∑ r : Listing I k, bit (distinct r ∧ assign r = x) =
      (k.factorial:ℝ) * bit ((slots x).card = k) := by
  have hh : ∀ p : Prop, ∀ [h : Decidable p], bit p = if p then 1 else 0 := by
    intro p _
    by_cases hp : p <;> simp [bit,hp]
  have hs (r : Listing I k) : bit (distinct r ∧ assign r = x) =
      if distinct r ∧ assign r = x then 1 else 0 := hh _
  simp only [hs,← sum_filter,sum_const,nsmul_eq_mul,mul_one,multiplicity]
  by_cases h : (slots x).card = k <;> simp [bit,h]

theorem expand_k (x : I → Slot) (k : ℕ) (r : ℝ) :
    ∑ q : Listing I k, r^k / k.factorial * bit (distinct q) * bit (assign q = x) =
      r^((slots x).card) * bit ((slots x).card = k) := by
  have he (q : Listing I k) : bit (distinct q) * bit (assign q = x) =
      bit (distinct q ∧ assign q = x) := by by_cases h : distinct q <;> simp [bit,h]
  simp only [mul_assoc,he,← mul_sum,count_assign]
  by_cases h : (slots x).card = k
  · rw [h,bit_true rfl,mul_one,mul_one,div_mul_cancel₀ _ (by positivity)]
  rw [bit_false h,mul_zero,mul_zero,mul_zero]

theorem series_to_finite (r : ℝ) (F : (I → Slot) → ℝ) :
    HasSum (fun k : ℕ => r^k / k.factorial *
      ∑ q : Listing I k, bit (distinct q) * F (assign q))
      (∑ x, r^((slots x).card) * F x) := by
  have he (k) : r^k / k.factorial *
      ∑ q : Listing I k, bit (distinct q) * F (assign q) =
        ∑ x, r^((slots x).card) * bit ((slots x).card = k) * F x := by
    simp only [← expand_k,sum_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp [bit]
  simp only [he]
  refine hasSum_sum fun x _ => ?_
  convert hasSum_ite_eq ((slots x).card) (r^((slots x).card)*F x) using 1
  ext k
  by_cases h : (slots x).card = k
  · subst k; simp [bit]
  simp [bit,h,Ne.symm h]

end Clock.Dyson

end Phase
end Ohmic
