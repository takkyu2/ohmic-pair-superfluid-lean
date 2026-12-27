module

public import Ohmic.PairOrder

/-! The conditional one-site odds give a volume-free self-avoiding path bound. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {V : Type} [DecidableEq V] [Fintype V] {w : Finset V → ℝ} {q : ℝ}

def eventSum (w : Finset V → ℝ) (F : Finset V → Prop) :=
  ∑ U, w U * bit (F U)

theorem mass_split (x : V) (f : Finset V → ℝ) :
    ∑ U, f U = ∑ U ∈ (univ.erase x).powerset, (f U + f (insert x U)) := by
  rw [sum_add_distrib,← sum_powerset_insert (notMem_erase _ _),insert_erase (mem_univ _)]
  simp

theorem price_one (hn : ∀ U, 0 ≤ w U) (ho : Odds.high w q) (hq : 0 ≤ q)
    (x : V) (F : Finset V → Prop) :
    eventSum w (fun U => x ∉ U ∧ F (insert x U)) ≤ q * eventSum w F := by
  rw [eventSum,eventSum,mass_split x,mass_split x (fun U => w U * bit (F U)),mul_sum]
  refine sum_le_sum fun U hU => ?_
  have hx : x ∉ U := fun h => notMem_erase x univ (mem_powerset.mp hU h)
  simp only [hx,not_false_eq_true,true_and,mem_insert_self,not_true_eq_false,false_and,
    bit_false (by simp : ¬False),mul_zero,add_zero]
  rw [mul_add,← mul_assoc q (w (insert x U))]
  exact (mul_le_mul_of_nonneg_right (ho x U hx) (bit_nn _)).trans
    (le_add_of_nonneg_left (mul_nonneg hq (mul_nonneg (hn _) (bit_nn _))))

omit [DecidableEq V] in
theorem price_union {I : Type} (hn : ∀ U, 0 ≤ w U) (S : Finset I)
    (F : I → Finset V → Prop) :
    eventSum w (fun U => ∃ i ∈ S, F i U) ≤ ∑ i ∈ S, eventSum w (F i) := by
  unfold eventSum
  rw [sum_comm (s:=S)]
  refine sum_le_sum fun U _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hn _)
  by_cases h : ∃ i ∈ S, F i U
  · obtain ⟨i,hi,hf⟩ := h
    exact (bit_le _).trans ((bit_true hf).symm.le.trans
      (single_le_sum (f:=fun i => bit (F i U)) (fun _ _ => bit_nn _) hi))
  rw [bit_false h]
  exact sum_nonneg fun _ _ => bit_nn _

/-- U collects all good sites and the vertices already visited. -/
def walk (B : V → Finset V) : ℕ → V → Finset V → Prop
  | 0, _, _ => True
  | n+1, x, U => x ∉ U ∧ ∃ y ∈ B x, walk B n y (insert x U)

def rarity : ℝ := 1/14

theorem scarce (hn : ∀ U, 0 ≤ w U) (ho : Odds.high w rarity)
    {B : V → Finset V} (hb : ∀ v, (B v).card ≤ 7) (n : ℕ) (x : V) :
    eventSum w (walk B n x) ≤ (1/2:ℝ)^n * ∑ U, w U := by
  induction n generalizing x with
  | zero => simp [eventSum,walk,bit_true]
  | succ n ih =>
    have hq : 0 ≤ rarity := by norm_num [rarity]
    refine le_trans (price_one hn ho hq x (fun U => ∃ y ∈ B x, walk B n y U)) ?_
    refine (mul_le_mul_of_nonneg_left (price_union hn (B x) (walk B n)) hq).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun y _ => ih y)) hq).trans ?_
    rw [nsmul_eq_mul,← mul_assoc,← mul_assoc,pow_succ']
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (sum_nonneg fun _ _ => hn _)
    have hh : ((B x).card:ℝ) ≤ 7 := by exact_mod_cast hb x
    unfold rarity
    linarith

end Clock.Dyson

end Phase
end Ohmic
