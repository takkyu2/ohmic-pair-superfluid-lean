module

public import Ohmic.Thin

/-! Conditional vacancies after observing an arbitrary set of retained bonds. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Thin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {H : E → Finset V} {r : ℝ} {p : Finset V → ℝ}

theorem split_site (v : V) (g : Finset V → ℝ) :
    ∑ t, g t = ∑ t ∈ ((Finset.univ : Finset V).erase v).powerset, (g t + g (insert v t)) := by
  rw [sum_add_distrib,← sum_powerset_insert (notMem_erase _ _),insert_erase (mem_univ _)]
  rfl

theorem force (hh : Odds.high p 1) (u : Finset V) :
    ∑ t, p t ≤ 2^u.card * ∑ t, p t * bit (u ⊆ t) := by
  induction u using Finset.induction_on with
  | empty => simp [bit]
  | @insert i u hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [split_site i,split_site i (fun t => p t * bit (insert i u ⊆ t)),mul_sum]
    refine sum_le_sum fun t ht => ?_
    have h : i ∉ t := fun he => notMem_erase i Finset.univ (mem_powerset.mp ht he)
    have hn : ¬ insert i u ⊆ t := fun he => h (he (mem_insert_self ..))
    have he : u ⊆ insert i t ↔ u ⊆ t :=
      ⟨fun e j hj => (mem_insert.mp (e hj)).resolve_left (by rintro rfl; contradiction),
        fun e => e.trans (Finset.subset_insert ..)⟩
    have he' : insert i u ⊆ insert i t ↔ u ⊆ t := by
      rw [Finset.insert_subset_iff,and_iff_right (mem_insert_self ..),he]
    simp only [bit_false hn,mul_zero,zero_add,he,he',← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [hh i t h]) (bit_nn _)

variable {z : ℕ}

omit [Fintype V] in
theorem observed (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : ∀ v, (incident H v).card ≤ z)
    (hp : ∀ t, 0 ≤ p t) (hh : Odds.high p (r^z)) (s : Finset E) :
    Odds.high (fun t => p t * lottery H r t s) 1 := by
  intro v t hv
  simp only [one_mul]
  have hc := pow_le_pow_of_le_one hr hr' (hz v)
  calc
    _ ≤ r^(incident H v).card * p (insert v t) * lottery H r t s :=
      mul_le_mul_of_nonneg_right ((hh v t hv).trans
        (mul_le_mul_of_nonneg_right hc (hp _))) (nn hr hr' _ _)
    _ ≤ _ := by
      rw [mul_comm _ (p _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (add_site hr hr' v t s) (hp _)

def pushed (H : E → Finset V) (r : ℝ) (p : Finset V → ℝ) (s : Finset E) :=
  ∑ t, p t * lottery H r t s

theorem retained (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hz : ∀ v, (incident H v).card ≤ z)
    (hc : ∀ i, (H i).card ≤ 2) (hp : ∀ t, 0 ≤ p t) (hh : Odds.high p (r^z)) :
    Odds.high (pushed H r p) (8*r) := by
  intro i s hi
  have h1 : r ≤ 1 := by linarith
  have hn (t : Finset V) (s : Finset E) : 0 ≤ p t * lottery H r t s :=
    mul_nonneg (hp t) (nn hr h1 t s)
  have h := force (observed hr h1 hz hp hh s) (H i)
  unfold pushed
  refine h.trans ((mul_le_mul_of_nonneg_right
    (show (2:ℝ)^(H i).card ≤ 4 by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hc i)).trans (by norm_num))
    (sum_nonneg fun t _ => mul_nonneg (hn _ _) (bit_nn _))).trans ?_)
  rw [show 8*r = 4*(2*r) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : H i ⊆ t
  · rw [bit_true ht,mul_one,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ratio hr hr' hi ht) (hp _)
  rw [bit_false ht,mul_zero]
  exact mul_nonneg (by positivity) (hn _ _)

end Thin

end Phase
end Ohmic
