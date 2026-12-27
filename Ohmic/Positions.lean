module

public import Ohmic.Choices

/-! Finite lists of labelled jumps with no repeated edge-slot positions. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {I : Type} {k : ℕ}

abbrev Listing (I : Type) (k : ℕ) := Fin k → I × Mark

def indexOf (r : Listing I k) (i) := (r i).1

def distinct (r : Listing I k) := Function.Injective (indexOf r)

def assign (r : Listing I k) (i : I) :=
  if h : ∃ j, indexOf r j = i then some (r h.choose).2 else none

theorem filled {r : Listing I k} (h : distinct r) (j : Fin k) :
    assign r (indexOf r j) = some (r j).2 := by
  have he : ∃ u, indexOf r u = indexOf r j := ⟨_,rfl⟩
  rw [assign,dite_eq_left he,h he.choose_spec]

theorem recover {r : Listing I k} {i : I} {m : Mark} (h : assign r i = some m) :
    ∃ j, indexOf r j = i ∧ (r j).2 = m := by
  unfold assign at h
  split at h
  · rename_i he
    exact ⟨he.choose,he.choose_spec,Option.some.inj h⟩
  contradiction

variable [Fintype I] [DecidableEq I]

def slots (x : I → Slot) := univ.filter fun i => x i ≠ none

theorem hit (r : Listing I k) : slots (assign r) = univ.image (indexOf r) := by
  ext i
  simp only [slots,mem_filter,mem_univ,true_and,mem_image]
  unfold assign
  split
  · rename_i h
    simpa using h
  simp_all

theorem card_hit {r : Listing I k} (h : distinct r) : (slots (assign r)).card = k := by
  rw [hit,card_image_of_injective _ h,card_univ,Fintype.card_fin]

omit [DecidableEq I] in
theorem slot_count (x : I → Slot) : (slots x).card = ∑ i, deg (x i) := by
  have he (i) : deg (x i) = if x i ≠ none then 1 else 0 := by cases x i <;> simp [deg]
  simp only [he,slots,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem prod_assign {G : Type} [CommMonoid G] {r : Listing I k} (h : distinct r)
    (f : I → Slot → G) (hf : ∀ i, f i none = 1) :
    ∏ i, f i (assign r i) = ∏ j, f (indexOf r j) (some (r j).2) := by
  rw [← prod_subset (subset_univ (slots (assign r))) (f:=fun i => f i (assign r i)) ?_,
    hit,prod_image h.injOn]
  · exact prod_congr rfl fun j _ => by rw [filled h]
  intro i _ hi
  simp only [slots,mem_filter,mem_univ,true_and,not_not] at hi
  rw [hi,hf]

theorem sum_assign {G : Type} [AddCommMonoid G] {r : Listing I k} (h : distinct r)
    (f : I → Slot → G) (hf : ∀ i, f i none = 0) :
    ∑ i, f i (assign r i) = ∑ j, f (indexOf r j) (some (r j).2) := by
  rw [← sum_subset (subset_univ (slots (assign r))) (f:=fun i => f i (assign r i)) ?_,
    hit,sum_image h.injOn]
  · exact sum_congr rfl fun j _ => by rw [filled h]
  intro i _ hi
  simp only [slots,mem_filter,mem_univ,true_and,not_not] at hi
  rw [hi,hf]

end Clock.Dyson

end Phase
end Ohmic
