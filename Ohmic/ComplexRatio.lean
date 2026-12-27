module

public import Ohmic.Rare

/-! The local activity sum is zero-free, with a norm ratio bound for variations touching a given set. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open LocalSum

variable {V : Type} [DecidableEq V] {N : V → Finset V} {a b : Finset V → ℂ}

theorem changes_one (ha : Sparse N a) (x : V) (U : Finset V) :
    ‖z a (insert x U)‖ ≤ 2 * ‖z a U‖ ∧ ‖z a U‖ ≤ 2 * ‖z a (insert x U)‖ := by
  by_cases h : x ∈ U
  · rw [insert_eq_of_mem h]
    constructor <;> linarith [norm_nonneg (z a U)]
  have he := LocalSum.delta ha (LocalSum.estimate ha U) h
  have h₁ := norm_sub_norm_le (z a (insert x U)) (z a U)
  have h₂ := norm_sub_norm_le (z a U) (z a (insert x U))
  rw [norm_sub_rev] at h₂
  constructor <;> linarith [norm_nonneg (z a U)]

theorem no_zero (ha : Sparse N a) (U : Finset V) : z a U ≠ 0 := by
  induction U using Finset.induction_on with
  | empty => simp [z_eq,ha.unit]
  | @insert x U _ ih =>
    intro h
    have hh := (changes_one ha x U).2
    rw [h,norm_zero,mul_zero] at hh
    exact (norm_pos_iff.mpr ih).not_ge hh

theorem complex_ratio (ha : Sparse N a) (hb : Sparse N b) (T U : Finset V)
    (he : ∀ S, Disjoint S T → a S = b S) :
    ‖z a U‖ ≤ 4^T.card * ‖z b U‖ := by
  have hh (W : Finset V) (hd : Disjoint W T) : z a W = z b W := by
    rw [z_eq,z_eq]
    exact sum_congr rfl fun S hS => he S (hd.mono_left (mem_powerset.mp hS))
  suffices ∀ S : Finset V, ‖z a (S ∪ (U \ T))‖ ≤ 4^S.card * ‖z b (S ∪ (U \ T))‖ by
    have hn := this (U ∩ T)
    rw [show U ∩ T ∪ (U \ T) = U by ext; simp] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right)) (norm_nonneg _))
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hh _ sdiff_disjoint]
  | @insert x S hx ih =>
    rw [insert_union,card_insert_of_notMem hx,pow_succ]
    have h := mul_le_mul_of_nonneg_left (changes_one hb x (S ∪ (U \ T))).2
      (show 0 ≤ (4:ℝ)^S.card by positivity)
    linarith only [(changes_one ha x (S ∪ (U \ T))).1,ih,h]

end Clock.Dyson

end Phase
end Ohmic
