module

public import Ohmic.Positions

/-! The exact factorial multiplicity of an unlabelled configuration of jumps. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def entry (x : I → Slot) (a : slots x) := (a.val,(x a.val).getD (false,false))

omit [DecidableEq I] in
theorem slot_hit (x : I → Slot) (a : slots x) : x a.val = some (entry x a).2 := by
  have h := (mem_filter.mp a.property).2
  cases he : x a.val with
  | none => contradiction
  | some m => simp [entry,he]

def listing (x : I → Slot) (e : Fin k ≃ ↥(slots x)) : Listing I k := entry x ∘ e

omit [DecidableEq I] in
theorem listed (x : I → Slot) (e : Fin k ≃ ↥(slots x)) :
    distinct (listing x e) := fun _ _ h => e.injective (Subtype.ext h)

theorem restore (x : I → Slot) (e : Fin k ≃ ↥(slots x)) : assign (listing x e) = x := by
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

def locate {r : Listing I k} (h : distinct r) : Fin k ≃ ↥(slots (assign r)) where
  toFun j := ⟨indexOf r j,by rw [hit]; exact mem_image_of_mem _ (mem_univ _)⟩
  invFun i := (show ∃ j, indexOf r j = i.val by simpa [hit] using i.property).choose
  left_inv j := h ((show ∃ i, indexOf r i = indexOf r j from ⟨j,rfl⟩).choose_spec)
  right_inv i := Subtype.ext ((show ∃ j, indexOf r j = i.val by simpa [hit] using i.property).choose_spec)

theorem relist {r : Listing I k} (h : distinct r) : listing (assign r) (locate h) = r := by
  funext j
  exact Prod.ext rfl (Option.some.inj ((slot_hit (assign r) (locate h j)).symm.trans (filled h j)))

theorem multiplicity (x : I → Slot) (k : ℕ) :
    (univ.filter fun r : Listing I k => distinct r ∧ assign r = x).card =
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

end Clock.Dyson

end Phase
end Ohmic
