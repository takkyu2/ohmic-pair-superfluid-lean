module

public import Ohmic.Offer

/-! Flatten the bins for scheduling while counting both holding cells at each seam. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n : ℕ}

abbrev Stamp (B n : ℕ) := Fin B × Fin n

def rank (i : Stamp B n) := i.1.val * n + i.2.val

def elapsed (a : Time B n) := a.1.val * n + a.2.val

theorem elapsed_bound (a : Time B n) : elapsed a ≤ B*n := by
  have := Nat.mul_le_mul_right n a.1.isLt
  rw [Nat.succ_mul] at this
  unfold elapsed
  omega

theorem rank_eq (i : Stamp B n) : (finProdFinEquiv i).val = rank i := by
  simp [finProdFinEquiv,rank,mul_comm,add_comm]

theorem rank_lt (i : Stamp B n) : rank i < B*n := (rank_eq i) ▸ (finProdFinEquiv i).isLt

theorem placed {j : ℕ} (h : j < B*n) : ∃ i : Stamp B n, rank i = j := by
  obtain ⟨i,he⟩ := (finProdFinEquiv (m:=B) (n:=n)).surjective ⟨j,h⟩
  exact ⟨i,(rank_eq i).symm.trans (congrArg Fin.val he)⟩

theorem rank_inj : Function.Injective (rank (B:=B) (n:=n)) := by
  intro a b h
  exact finProdFinEquiv.injective (Fin.ext (by rw [rank_eq,rank_eq,h]))

theorem past (i : Stamp B n) (a : Time B n) :
    rank i < elapsed a ↔ i.1 < a.1 ∨ i.1 = a.1 ∧ i.2.val < a.2.val := by
  unfold rank elapsed
  rcases lt_trichotomy i.1 a.1 with h|h|h
  · have hh := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at hh
    omega
  · rw [h]
    omega
  have hh := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at hh
  omega

theorem cursor_flat (f : Slot → ℤ) (x : Stream B n) (a : Time B n) :
    cursor f x a = ∑ i : Stamp B n, if rank i < elapsed a then f (x i.1 i.2) else 0 := by
  rw [Fintype.sum_prod_type]
  let g (b : Fin B) := if b = a.1 then pre f (x b) a.2.val else 0
  have hg : ∑ b, g b = pre f (x a.1) a.2.val := by simp [g]
  rw [cursor,← hg,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : b = a.1
  · subst b
    simp [g,pre,past]
  by_cases hb : b < a.1
  · simp [g,total,past,h,hb]
  simp [g,past,h,hb]

theorem key_inj (hn : 0 < n) :
    Function.Injective (fun a : Time B n => (elapsed a,decide (a.2.val = n))) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  simp only [Prod.mk.injEq,elapsed,decide_eq_decide] at h
  rcases lt_trichotomy a b with h'|h'|h'
  · have hh := Nat.mul_le_mul_right n h'
    rw [Nat.succ_mul] at hh
    omega
  · subst b
    exact congrArg (fun k => (a,k)) (show i = j from Fin.ext (Nat.add_left_cancel h.1))
  have hh := Nat.mul_le_mul_right n h'
  rw [Nat.succ_mul] at hh
  omega

theorem holding_cells (B : ℕ) (hn : 0 < n) (u v : ℕ) :
    (univ.filter (fun a : Time B n => u < elapsed a ∧ elapsed a ≤ v)).card ≤ 2*(v-u) := by
  have h : (Ioc u v ×ˢ (univ : Finset Bool)).card = 2*(v-u) := by
    simp [card_product,Nat.card_Ioc,mul_comm]
  rw [← h]
  exact card_le_card_of_injOn (fun a => (elapsed a,decide (a.2.val = n)))
    (fun a ha => mem_product.mpr ⟨mem_Ioc.mpr (mem_filter.mp ha).2,mem_univ _⟩)
    (key_inj hn).injOn

end Clock

end Phase
end Ohmic
