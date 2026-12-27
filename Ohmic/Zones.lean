module

public import Ohmic.Itinerary

/-! One hop in each of N equal zones bounds the discrepancy at every holding time. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {M N t a b : ℕ} {i j : Fin N}

def zone (M : ℕ) (i : Fin N) (u : ℕ) := i.val * M ≤ N*u ∧ N*u < (i.val+1)*M

theorem zone.before (hi : zone M i a) (hj : zone M j b) (hij : i < j) : a < b := by
  exact lt_of_mul_lt_mul_left
    (hi.2.trans_le ((Nat.mul_le_mul_right _ (show i.val + 1 ≤ j.val from hij)).trans hj.1))
    (Nat.zero_le _)

theorem zone.same (hi : zone M i a) (hj : zone M j a) : i = j :=
  le_antisymm (le_of_not_gt (fun h => (lt_irrefl _) (hj.before hi h)))
    (le_of_not_gt fun h => (lt_irrefl _) (hi.before hj h))

theorem zone.bound (hi : zone M i a) : a < M :=
  lt_of_mul_lt_mul_left (hi.2.trans_le (Nat.mul_le_mul_right _ i.isLt)) (Nat.zero_le _)

theorem count_prefix (N k : ℕ) : (univ.filter (fun i : Fin N => i.val < k)).card = min N k := by
  rw [← card_range (min N k)]
  refine card_bij (fun i _ => i.val) (fun i hi =>
    mem_range.mpr (lt_min i.isLt (mem_filter.mp hi).2)) (fun _ _ _ _ h => Fin.ext h) ?_
  intro j hj
  have h := lt_min_iff.mp (mem_range.mp hj)
  exact ⟨⟨j,h.1⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩,rfl⟩

def passed (s : Fin N → ℕ) (u : ℕ) := (univ.filter fun i => s i < u).card

theorem lag {s : Fin N → ℕ} (h : ∀ i, zone M i (s i)) (hm : 0 < M)
    (hn : 0 < N) (ht : t ≤ M) :
    passed s t * M ≤ N*t + M ∧ N*t ≤ passed s t * M + M := by
  let k := N*t / M
  have h₁ : k*M ≤ N*t := Nat.div_mul_le_self _ _
  have h₂ : N*t < (k+1)*M := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self k)
  have hk : k ≤ N := le_of_mul_le_mul_right (h₁.trans (Nat.mul_le_mul_left N ht)) hm
  have ha : k ≤ passed s t := by
    rw [← min_eq_right hk,← count_prefix]
    apply card_le_card
    intro i hi
    have he := (h i).2.trans_le ((Nat.mul_le_mul_right M
      (show i.val+1 ≤ k from (mem_filter.mp hi).2)).trans h₁)
    exact mem_filter.mpr ⟨mem_univ _,lt_of_mul_lt_mul_left he (Nat.zero_le _)⟩
  have hb : passed s t ≤ k+1 := by
    refine le_trans ?_ (min_le_right N (k+1))
    rw [← count_prefix]
    apply card_le_card
    intro i hi
    have he := lt_of_le_of_lt (h i).1 ((Nat.mul_lt_mul_of_pos_left (mem_filter.mp hi).2 hn).trans h₂)
    exact mem_filter.mpr ⟨mem_univ _,lt_of_mul_lt_mul_right he (Nat.zero_le _)⟩
  have h₃ := Nat.mul_le_mul_right M ha
  have h₄ := Nat.mul_le_mul_right M hb
  rw [Nat.succ_mul] at h₂ h₄
  omega

/-- Discrepancy from the straight line joining the two currents at the time ends. -/
def shadowing {B n : ℕ} (x : Stream B n) (K : ℕ) :=
  ∀ (d : Bool) (a : Time B n), |amps d x a * ↑(B*n) - flux d x * ↑(elapsed a)| ≤ ↑(K*(B*n))

end Clock

end Phase
end Ohmic
