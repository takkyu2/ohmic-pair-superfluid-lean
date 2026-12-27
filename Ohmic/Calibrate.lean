module

public import Ohmic.Typical

/-! Sharp pulse energy at a regular center, including the nonlocal thermal zero mode. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {I : Type} [Fintype I] {B n K : ℕ} {w C θ : ℝ}

theorem avg_cs (f g : I → ℝ) : mean (fun i => f i * g i) ^ 2 ≤
    mean (fun i => f i ^ 2) * mean (fun i => g i ^ 2) := by
  rw [mean,mean,mean,mul_pow,mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem avg_bit (s : Finset (Fin B)) :
    mean (fun i : Time B n => bit (i.1 ∈ s) ^ 2) = (s.card:ℝ)/B := by
  rw [avg_pair]
  simp only [mean_const]
  have he : ∑ i, bit (i ∈ s)^2 = (s.card:ℝ) := by
    have e (i : Fin B) : bit (i ∈ s)^2 = if i ∈ s then (1:ℝ) else 0 := by
      by_cases h : i ∈ s <;> simp [h,bit]
    simp [e]
  simp only [mean,he,Fintype.card_fin,div_eq_inv_mul]

theorem support_avg [NeZero B] {s : Finset (Fin B)} {f : Time B n → ℝ}
    (hs : s.card ≤ K) (hf : ∀ a, a.1 ∉ s → f a = 0) :
    mean f ^ 2 ≤ (K:ℝ) / B * mean (fun a => f a ^ 2) := by
  have h := avg_cs (fun a : Time B n => bit (a.1 ∈ s)) f
  have h' : (fun a => bit (a.1 ∈ s) * f a) = f := by
    funext a
    by_cases ha : a.1 ∈ s
    · rw [bit_true ha,one_mul]
    rw [hf a ha,mul_zero]
  rw [h',avg_bit] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity))
    (mean_lower fun _ => sq_nonneg _))

theorem action_sparse [NeZero B] {t : Time B n → ℝ} (hw : 0 < w) (hu : w < 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) {s : Finset (Fin B)} {f : Time B n → ℝ}
    (hs : s.card ≤ K) (hf : ∀ a, a.1 ∉ s → f a = 0)
    (hθ : θ ≤ (1-K/(B:ℝ)) / (1+w)) :
    θ*C^2 * mean (fun a => f a ^ 2) ≤ action w C t f := by
  have h := mean_mono fun i => mean_mono fun j =>
    mul_le_mul_of_nonneg_right (profile_bound hw hu (ht i) (ht j)).1 (sq_nonneg (f i - f j))
  simp only [meanL,avg_square] at h
  have hn : 0 ≤ mean (fun a => f a ^ 2) := mean_lower fun _ => sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ (sq_nonneg C)) hn)
    (le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ C^2/2 by positivity)))
  have hh := mul_le_mul_of_nonneg_left (support_avg hs hf)
    (show 0 ≤ C^2 / (1+w) by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

def energy (x : Stream B n) := mean (fun a => (signal x a : ℝ)^2)

def absorb (c : ℝ) (x : Stream B n) := Real.exp (-(c * energy x))

theorem energy_nn (x : Stream B n) : 0 ≤ energy x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem absorb_pos (c : ℝ) (x : Stream B n) : 0 < absorb c x := Real.exp_pos _

theorem absorb_le {c : ℝ} (h : 0 ≤ c) (x : Stream B n) : absorb c x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h (energy_nn x)))

theorem absorb_anti {a b : ℝ} (h : a ≤ b) (x : Stream B n) : absorb b x ≤ absorb a x :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (energy_nn x)))

variable {V E : Type} [Fintype E] [DecidableEq V] {H : E → Finset V}
    {A : E → V → ℤ} {v : V} {x : E → Stream B n}

def UnitEnds (H : E → Finset V) (A : E → V → ℤ) :=
  ∀ e, ∀ v ∈ H e, (A e v : ℝ)^2 = 1

omit [Fintype E] in
theorem avg_sum (s : Finset E) (f : E → I → ℝ) :
    mean (fun i => ∑ e ∈ s, f e i) = ∑ e ∈ s, mean (f e) := by
  simp only [mean,← mul_sum]
  rw [sum_comm]

theorem Typical.mean_sq (h : Typical H v K x) (ha : Linked H A) (he : UnitEnds H A) :
    mean (fun a => (path A signal v x a : ℝ)^2) =
      ∑ e ∈ Thin.incident H v, energy (x e) := by
  have h' (a : Time B n) : (path A signal v x a : ℝ)^2 =
      ∑ e ∈ Thin.incident H v, (signal (x e) a : ℝ)^2 := by
    rw [h.split ha]
    exact sum_congr rfl fun e h₁ => by rw [he e v (mem_filter.mp h₁).2,mul_one]
  simp only [h']
  exact avg_sum _ (fun e a => (signal (x e) a : ℝ)^2)

omit [Fintype E] in
theorem absorb_product (s : Finset E) (x : E → Stream B n) (a : ℝ) :
    (∏ e ∈ s, absorb a (x e)) = Real.exp (-(a * ∑ e ∈ s, energy (x e))) := by
  simp only [absorb,← Real.exp_sum,sum_neg_distrib,← mul_sum]

theorem Typical.upper [NeZero B] (h : Typical H v K x) (ha : Linked H A) (he : UnitEnds H A)
    {t : Time B n → ℝ} (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hθ : θ ≤ (1-K/(B:ℝ)) / (1+w)) :
    bath A w C t v x ≤ ∏ e ∈ Thin.incident H v, absorb (θ*C^2) (x e) := by
  rw [absorb_product,← h.mean_sq ha he]
  exact Real.exp_le_exp.mpr (neg_le_neg (action_sparse hw hu ht h.limit
    (fun a hz => by simp [h.zero ha a hz]) hθ))

end Clock

end Phase
end Ohmic
