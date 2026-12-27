module

public import Ohmic.Scale

/-! A local expansion with a bounded overlap graph. No enumeration of lattice animals is needed. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace LocalSum

variable {V : Type} [DecidableEq V]

def rim (N : V → Finset V) (S : Finset V) := S.biUnion N

def sumOn (a : Finset V → ℂ) (S U : Finset V) := ∑ T ∈ U.powerset, a (S ∪ T)

def z (a : Finset V → ℂ) := sumOn a ∅

def budget : ℝ := 1/1024

structure Sparse (N : V → Finset V) (a : Finset V → ℂ) : Prop where
  bound : ∀ x, (N x).card ≤ 6
  unit : a ∅ = 1
  small : ∀ S, ‖a S‖ ≤ budget ^ S.card
  apart : ∀ S T, Disjoint S T → Disjoint (rim N S) T → a (S ∪ T) = a S * a T

variable {N : V → Finset V} {a : Finset V → ℂ} {S U : Finset V} {x : V}

theorem z_eq (a : Finset V → ℂ) (U : Finset V) : z a U = ∑ T ∈ U.powerset, a T := by
  simp [z,sumOn]

theorem factor (h : Sparse N a) (hd : Disjoint S U) (he : Disjoint (rim N S) U) :
    sumOn a S U = a S * z a U := by
  rw [sumOn,z_eq,mul_sum]
  exact sum_congr rfl fun T hT =>
    h.apart _ _ (hd.mono_right (mem_powerset.mp hT)) (he.mono_right (mem_powerset.mp hT))

theorem budget_pos : 0 < budget := by norm_num [budget]

def limit (N : V → Finset V) (S U : Finset V) : ℝ :=
  budget^S.card * 2^((rim N S ∩ U).card)

theorem limit_pos (N : V → Finset V) (S U : Finset V) : 0 < limit N S U := by
  have := budget_pos
  unfold limit
  positivity

theorem base (N : V → Finset V) (U : Finset V) : limit N ∅ U = 1 := by simp [limit,rim]

theorem grow (h : Sparse N a) (hx : x ∉ S) (U : Finset V) :
    limit N (insert x S) U ≤ limit N S U / 16 := by
  have hb : ((rim N (insert x S)) ∩ U).card ≤ 6 + (rim N S ∩ U).card := by
    rw [rim,biUnion_insert,union_inter_distrib_right]
    exact (card_union_le ..).trans (Nat.add_le_add_right
      ((card_le_card inter_subset_left).trans (h.bound x)) _)
  have he := pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) hb
  rw [pow_add] at he
  rw [limit,card_insert_of_notMem hx,pow_succ,limit]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg (pow_nonneg budget_pos.le _) budget_pos.le)).trans ?_
  unfold budget
  exact le_of_eq (by ring)

theorem twice (hx : x ∈ rim N S) (hu : x ∉ U) :
    limit N S (insert x U) = 2 * limit N S U := by
  rw [limit,inter_insert_of_mem hx,card_insert_of_notMem (fun e => hu (mem_inter.mp e).2),
    pow_succ,limit]
  ring

theorem step (a : Finset V → ℂ) (S : Finset V) (hx : x ∉ U) :
    sumOn a S (insert x U) = sumOn a S U + sumOn a (insert x S) U := by
  simp only [sumOn,sum_powerset_insert hx,union_insert,insert_union]

def Estimate (N : V → Finset V) (a : Finset V → ℂ) (U : Finset V) :=
  ∀ S, Disjoint S U → ‖sumOn a S U‖ ≤ limit N S U * ‖z a U‖

theorem delta (h : Sparse N a) (hu : Estimate N a U) (hx : x ∉ U) :
    ‖z a (insert x U) - z a U‖ ≤ ‖z a U‖ / 16 := by
  have hh := (hu {x} (by simp [hx])).trans (mul_le_mul_of_nonneg_right
    (grow h (notMem_empty x) U) (norm_nonneg _))
  rw [base] at hh
  rw [z,step a ∅ hx,add_sub_cancel_left]
  change ‖sumOn a {x} U‖ ≤ ‖z a U‖ / 16
  linarith only [hh]

theorem estimate (h : Sparse N a) (U : Finset V) : Estimate N a U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro S hd
    by_cases he : Disjoint (rim N S) U
    · rw [factor h hd he,norm_mul,limit,disjoint_iff_inter_eq_empty.mp he,card_empty,pow_zero,mul_one]
      exact mul_le_mul_of_nonneg_right (h.small _) (norm_nonneg _)
    obtain ⟨x,hx,hU⟩ := Finset.not_disjoint_iff.mp he
    have ht := ih _ (erase_ssubset hU)
    have hs : x ∉ S := fun hx' => disjoint_left.mp hd hx' hU
    have hg : Disjoint S (U.erase x) := hd.mono_right (erase_subset ..)
    have hi : Disjoint (insert x S) (U.erase x) := by simp [hg]
    have hb := ht S hg
    have hc := (ht _ hi).trans (mul_le_mul_of_nonneg_right
      (grow h hs (U.erase x)) (norm_nonneg _))
    have hz := delta h ht (notMem_erase x U)
    rw [← insert_erase hU,step a S (notMem_erase x U),twice hx (notMem_erase x U)]
    refine (norm_add_le ..).trans ?_
    have hl := norm_sub_norm_le (z a (U.erase x)) (z a (insert x (U.erase x)))
    rw [norm_sub_rev] at hl
    have hk := mul_le_mul_of_nonneg_left (hl.trans hz) (limit_pos N S (U.erase x)).le
    linarith only [hb,hc,hk,mul_nonneg (limit_pos N S (U.erase x)).le (norm_nonneg (z a (U.erase x)))]

end LocalSum

end Phase
end Ohmic
