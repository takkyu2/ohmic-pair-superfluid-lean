module

public import Ohmic.HotSeam

/-! Bound winding squared by a sum of exponential weights at individual sites. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] {B n l : ℕ}
    {H : E → Finset V} {b : E → V × V} {a : E → ℤ} {d : V → ℕ}

theorem count_total (hc : ∀ e, (H e).card = 2) (u : E → Stream B n) :
    ∑ i, count H visits i u = ∑ e, 2 * visits (u e) := by
  simp only [count,Thin.incident,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul]

theorem wind_count (hc : crossCut b a d l) (u : E → Stream B n) (s : Bool)
    (hw : ∀ e, (corners b e).card = 2) :
    |W s a (flows u)| ≤ ∑ i, (count (corners b) visits i u:ℝ) := by
  rw [← Nat.cast_sum,count_total hw,W,← Int.cast_abs]
  suffices ht : |wind s a (flows u)| ≤ ((∑ e, 2 * visits (u e):ℕ):ℤ) by exact_mod_cast ht
  simp only [wind,tally,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  by_cases h : a e = 0
  · simp [h]
  rw [(hc e h).1,mul_one]
  exact channel_bound s (u e)

theorem quadratic (k : ℕ) : (k:ℝ)^2 ≤ 16^k := by
  have h : (k:ℝ) ≤ 4^k := by
    have hu : k ≤ 4^k := (Nat.lt_two_pow_self (n:=k)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
    exact_mod_cast hu
  rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

theorem wind_square (hc : crossCut b a d l) (u : E → Stream B n) (s : Bool)
    (hw : ∀ e, (corners b e).card = 2) :
    W s a (flows u) ^ 2 ≤
      (Fintype.card V:ℝ) * ∑ i, (16:ℝ) ^ count (corners b) visits i u := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ))
    (fun i => (count (corners b) visits i u:ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (wind_count hc u s hw) _).trans
    (he.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun _ _ => quadratic _)) (by positivity)))

end Ohmic.Phase.Clock.Dyson.Hot
