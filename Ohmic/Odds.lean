module

public import Ohmic.Twist

/-! A product coin between two laws with separated one-edge odds. Neither law needs positive association. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Odds

variable {E : Type} [DecidableEq E] {p q f : Finset E → ℝ} {a : ℝ}

def high (p : Finset E → ℝ) (a : ℝ) :=
  ∀ i s, i ∉ s → p s ≤ a * p (insert i s)

def low (p : Finset E → ℝ) (a : ℝ) :=
  ∀ i s, i ∉ s → a * p (insert i s) ≤ p s

def drop (i : E) (p : Finset E → ℝ) (s : Finset E) := p s + p (insert i s)

def reset (a : ℝ) (i : E) (f : Finset E → ℝ) (s : Finset E) :=
  (a*f s + f (insert i s)) / (a+1)

theorem step (ha : 0 ≤ a) (p : Finset E → ℝ) (i : E) (s : Finset E) :
    (p s * f s + p (insert i s) * f (insert i s)) - drop i p s * reset a i f s =
      (a*p (insert i s)-p s) * ((f (insert i s)-f s)/(a+1)) := by
  have h : 0 < a+1 := by positivity
  unfold drop reset
  field_simp
  ring

theorem order (ha : 0 ≤ a) (u : Finset E) (hf : Monotone f)
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (h : ∀ i ∈ u, ∀ s, i ∉ s → p s ≤ a * p (insert i s))
    (k : ∀ i ∈ u, ∀ s, i ∉ s → a * q (insert i s) ≤ q s) :
    (∑ s ∈ u.powerset, p s) * (∑ s ∈ u.powerset, q s*f s) ≤
      (∑ s ∈ u.powerset, q s) * (∑ s ∈ u.powerset, p s*f s) := by
  induction u using Finset.induction_on generalizing p q f with
  | empty => simp; exact le_of_eq (by ring)
  | @insert i u hi ih =>
    have hm : Monotone (reset a i f) := fun _ _ hst => div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (hf hst) ha)
        (hf (Finset.insert_subset_insert i hst))) (by positivity)
    have r := ih (p:=drop i p) (q:=drop i q) hm (fun s => add_nonneg (hp _) (hp _))
      (fun s => add_nonneg (hq _) (hq _)) (by
        intro j hj s hs
        have hij : i ≠ j := by rintro rfl; contradiction
        have m := h j (mem_insert_of_mem hj)
        rw [drop,drop,Finset.insert_comm,mul_add]
        exact add_le_add (m s hs) (m _ (by simp [hij.symm,hs]))) (by
        intro j hj s hs
        have hij : i ≠ j := by rintro rfl; contradiction
        have m := k j (mem_insert_of_mem hj)
        rw [drop,drop,Finset.insert_comm,mul_add]
        exact add_le_add (m s hs) (m _ (by simp [hij.symm,hs])))
    simp only [sum_powerset_insert hi,← sum_add_distrib]
    have hn (s) : 0 ≤ (f (insert i s)-f s)/(a+1) :=
      div_nonneg (sub_nonneg.mpr (hf (Finset.subset_insert ..))) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => add_nonneg (hp _) (hp _)))
      (r.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => add_nonneg (hq _) (hq _))))
    · refine sum_le_sum fun s hs => sub_nonpos.mp ?_
      rw [step ha]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (k i (mem_insert_self ..) s (fun he => hi (mem_powerset.mp hs he)))) (hn _)
    · refine sum_le_sum fun s hs => sub_nonneg.mp ?_
      rw [step ha]
      exact mul_nonneg
        (sub_nonneg.mpr (h i (mem_insert_self ..) s (fun he => hi (mem_powerset.mp hs he)))) (hn _)

end Odds

end Phase
end Ohmic
