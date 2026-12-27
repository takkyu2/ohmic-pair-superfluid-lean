module

public import Ohmic.WindDrag

/-! Labelled jumps on an arbitrary finite alphabet and the exact size of each assignment fiber. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {I E : Type} {k : ℕ}

abbrev Listing (I E : Type) (k : ℕ) := Fin k → I × E

def indexOf (r : Listing I E k) (i) := (r i).1

def distinct (r : Listing I E k) := Function.Injective (indexOf r)

def assign (r : Listing I E k) (i : I) :=
  if h : ∃ j, indexOf r j = i then some (r h.choose).2 else none

theorem filled {r : Listing I E k} (h : distinct r) (j : Fin k) :
    assign r (indexOf r j) = some (r j).2 := by
  have he : ∃ u, indexOf r u = indexOf r j := ⟨_,rfl⟩
  rw [assign,dite_eq_left he,h he.choose_spec]

theorem recover {r : Listing I E k} {i : I} {m : E} (h : assign r i = some m) :
    ∃ j, indexOf r j = i ∧ (r j).2 = m := by
  unfold assign at h
  split at h
  · rename_i he
    exact ⟨he.choose,he.choose_spec,Option.some.inj h⟩
  contradiction

variable [Fintype I] [DecidableEq I]

def slots (x : I → Option E) := univ.filter fun i => x i ≠ none

theorem hit (r : Listing I E k) : slots (assign r) = univ.image (indexOf r) := by
  ext i
  simp only [slots,mem_filter,mem_univ,true_and,mem_image]
  unfold assign
  split
  · rename_i h
    simpa using h
  simp_all

theorem card_hit {r : Listing I E k} (h : distinct r) : (slots (assign r)).card = k := by
  rw [hit,card_image_of_injective _ h,card_univ,Fintype.card_fin]

theorem prod_assign {G : Type} [CommMonoid G] {r : Listing I E k} (h : distinct r)
    (f : I → Option E → G) (hf : ∀ i, f i none = 1) :
    ∏ i, f i (assign r i) = ∏ j, f (indexOf r j) (some (r j).2) := by
  rw [← prod_subset (subset_univ (slots (assign r))) (f:=fun i => f i (assign r i)) ?_,
    hit,prod_image h.injOn]
  · exact prod_congr rfl fun j _ => by rw [filled h]
  intro i _ hi
  simp only [slots,mem_filter,mem_univ,true_and,not_not] at hi
  rw [hi,hf]

theorem sum_assign {G : Type} [AddCommMonoid G] {r : Listing I E k} (h : distinct r)
    (f : I → Option E → G) (hf : ∀ i, f i none = 0) :
    ∑ i, f i (assign r i) = ∑ j, f (indexOf r j) (some (r j).2) := by
  rw [← sum_subset (subset_univ (slots (assign r))) (f:=fun i => f i (assign r i)) ?_,
    hit,sum_image h.injOn]
  · exact sum_congr rfl fun j _ => by rw [filled h]
  intro i _ hi
  simp only [slots,mem_filter,mem_univ,true_and,not_not] at hi
  rw [hi,hf]

omit [DecidableEq I] in
theorem present (x : I → Option E) (a : slots x) : ∃ m, x a.val = some m :=
  Option.ne_none_iff_exists'.mp (mem_filter.mp a.property).2

def entry (x : I → Option E) (a : slots x) := (a.val,(present x a).choose)

omit [DecidableEq I] in
theorem slot_hit (x : I → Option E) (a : slots x) : x a.val = some (entry x a).2 :=
  (present x a).choose_spec

def listing (x : I → Option E) (e : Fin k ≃ ↥(slots x)) : Listing I E k := entry x ∘ e

omit [DecidableEq I] in
theorem listed (x : I → Option E) (e : Fin k ≃ ↥(slots x)) :
    distinct (listing x e) := fun _ _ h => e.injective (Subtype.ext h)

theorem restore (x : I → Option E) (e : Fin k ≃ ↥(slots x)) : assign (listing x e) = x := by
  funext i
  by_cases hi : i ∈ slots x
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have he : indexOf (listing x e) j = i := congrArg Subtype.val hj
    rw [← he,filled (listed x e)]
    exact (slot_hit x (e j)).symm
  have he : ¬ ∃ j, indexOf (listing x e) j = i := by
    rintro ⟨j,rfl⟩
    exact hi (e j).property
  rw [assign,dite_eq_right he]
  simp [slots] at hi
  exact hi.symm

def locate {r : Listing I E k} (h : distinct r) : Fin k ≃ ↥(slots (assign r)) where
  toFun j := ⟨indexOf r j,by rw [hit]; exact mem_image_of_mem _ (mem_univ _)⟩
  invFun i := (show ∃ j, indexOf r j = i.val by simpa [hit] using i.property).choose
  left_inv j := h ((show ∃ i, indexOf r i = indexOf r j from ⟨j,rfl⟩).choose_spec)
  right_inv i := Subtype.ext ((show ∃ j, indexOf r j = i.val by simpa [hit] using i.property).choose_spec)

theorem relist {r : Listing I E k} (h : distinct r) : listing (assign r) (locate h) = r := by
  funext j
  exact Prod.ext rfl (Option.some.inj ((slot_hit (assign r) (locate h j)).symm.trans (filled h j)))

theorem multiplicity [Fintype E] (x : I → Option E) (k : ℕ) :
    (univ.filter fun r : Listing I E k => distinct r ∧ assign r = x).card =
      if (slots x).card = k then k.factorial else 0 := by
  by_cases h : (slots x).card = k
  · rw [ite_eq_left h]
    let e := Fintype.equivOfCardEq (α:=Fin k) (β:=↥(slots x)) (by simp [h])
    have hc : (univ : Finset (Fin k ≃ ↥(slots x))).card = k.factorial := by
      rw [card_univ,Fintype.card_equiv e]
      simp
    rw [← hc,eq_comm]
    refine card_bij (fun e _ => listing x e) (fun e _ =>
      mem_filter.mpr ⟨mem_univ _,listed x e,restore x e⟩) ?_ ?_
    · intro a _ b _ he
      exact Equiv.ext fun i => Subtype.ext (congrArg Prod.fst (congrFun he i))
    intro r hr
    obtain ⟨hh,rfl⟩ := (mem_filter.mp hr).2
    exact ⟨locate hh,mem_univ _,relist hh⟩
  rw [ite_eq_right h,card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun r hr => h ((congrArg (fun y => (slots y).card) (mem_filter.mp hr).2.2).symm.trans
    (card_hit (mem_filter.mp hr).2.1))

end Ohmic.Slice
