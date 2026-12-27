module

public import Ohmic.Fare

/-! The triple Bessel law costs at most the available train mass, even after aliasing. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Bessel

variable {t r a : ℝ}

theorem rescale_d (t a : ℝ) (i : ℤ) : d (t*a) i = d t i * a^i.toNat := by
  unfold d onInt
  split
  · simp [poisson,mul_pow]
    ring
  rw [zero_mul]

theorem price_I (ht : 0 < t) (ha : 1 ≤ a) {j : ℤ} {n : ℕ} (hn : n ≤ j.natAbs) :
    I t j * a^n ≤ I (t*a) j := by
  have h₁ := (law ht).pair_sum j
  have h₂ := (law (mul_pos ht (zero_lt_one.trans_le ha))).pair_sum j
  unfold I
  rw [← h₁.tsum_eq,← h₂.tsum_eq,← tsum_mul_right]
  apply (h₁.summable.mul_right _).tsum_le_tsum _ h₂.summable
  intro i
  dsimp only [pairWt]
  rw [rescale_d,rescale_d,mul_mul_mul_comm (d t (i+j)),← pow_add]
  by_cases hi : 0 ≤ i
  · by_cases hk : 0 ≤ i+j
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega))
        (mul_nonneg ((law ht).nn _) ((law ht).nn _))
    simp [d,onInt,hk]
  simp [d,onInt,hi]

theorem zero_ge (ht : 0 < t) : 1 ≤ I t 0 := by
  have h := (law ht).pair_sum 0
  have hh := h.summable.le_tsum 0 (fun i _ => (law ht).pair_nn ..)
  rw [h.tsum_eq] at hh
  simpa [I,pairWt,d,onInt,poisson] using hh

theorem I_total (ht : 0 < t) (j : ℤ) : I t j ≤ Real.exp (2*t) :=
  ((total ht).summable.le_tsum _ (fun _ _ => (pos ht _).le)).trans_eq (total ht).tsum_eq

theorem price_B (ht : 0 < t) (ha : 1 ≤ a) {j : ℤ} {n : ℕ} (hn : n ≤ j.natAbs) :
    B t j * a^n ≤ Real.exp (2*(t*a)) := by
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_self (pos ht _).le (zero_ge ht))
    (pow_nonneg (zero_le_one.trans ha) n)) ?_
  exact (price_I ht ha hn).trans (I_total (mul_pos ht (zero_lt_one.trans_le ha)) _)

theorem weighted_tail (ht : 0 < t) (hr : 0 < r) (ha : 1 ≤ a) (n : ℕ) (P : ℤ → Prop)
    (hp : ∀ j, P j → n ≤ j.natAbs) :
    (∑' j, core t r j * bit (P j)) * (a^3)^n ≤ Real.exp ((2*t+4*r)*a) := by
  have h₁ := ((core_weight ht hr).mask P).sum
  have h₂ := ((total (mul_pos ht (zero_lt_one.trans_le ha))).mul_right
    (Real.exp (2*(r*a))^2))
  have he : Real.exp ((2*t+4*r)*a) = Real.exp (2*(t*a)) * Real.exp (2*(r*a))^2 := by
    rw [sq,← Real.exp_add,← Real.exp_add]; ring_nf
  rw [he,← h₂.tsum_eq,← tsum_mul_right]
  refine (h₁.mul_right _).tsum_le_tsum (fun j => ?_) h₂.summable
  have hn := (pos (mul_pos ht (zero_lt_one.trans_le ha)) j).le
  by_cases hj : P j
  · rw [bit_true hj,mul_one,core,← pow_mul,Nat.mul_comm 3,pow_mul]
    convert mul_le_mul (price_I ht ha (hp j hj)) (pow_le_pow_left₀
      (mul_nonneg (B_pos hr _).le (pow_nonneg (zero_le_one.trans ha) _))
      (price_B hr ha (hp j hj)) 2) (sq_nonneg _) hn using 1
    ring
  rw [bit_false hj,mul_zero,zero_mul]
  exact mul_nonneg hn (sq_nonneg _)

theorem high_budget (ht : 0 < t) (hr : 0 < r) {L C : ℝ} (hl : 0 < L) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℤ → Prop, (∀ j, P j → N ≤ j.natAbs) →
    L * (∑' j, core t r j * bit (P j)) ≤ (C / (N:ℝ)^2)^N := by
  let K := max L 1
  have hk : 1 ≤ K := le_max_right ..
  have hv := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hc
  filter_upwards [hv.eventually (eventually_ge_atTop (K * Real.exp (2*t+4*r))),
    eventually_ge_atTop 1] with N hn hp
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hp
  have hN : 0 < (N:ℝ) := by positivity
  intro P hP
  have h1 := weighted_tail ht hr hn' N P hP
  rw [mul_comm _ (N:ℝ),Real.exp_nat_mul] at h1
  apply le_of_mul_le_mul_right _ (show 0 < ((N:ℝ)^3)^N by positivity)
  rw [mul_assoc,← mul_pow,show C / (N:ℝ)^2 * (N:ℝ)^3 = N*C by field_simp]
  refine le_trans (mul_le_mul_of_nonneg_left h1 hl.le) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hk)
    (Real.exp_pos _).le) hn N)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((le_max_left L 1).trans
    (by simpa only [pow_one,K] using pow_le_pow_right₀ hk hp)) (by positivity)

end Bessel

end Phase
end Ohmic
