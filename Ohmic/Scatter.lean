module

public import Ohmic.Calibrate

/-! Separate lower bounds when rare long strings can overlap the ordinary pulses. -/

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

variable {E V : Type} {B n : ℕ} {w C L a d : ℝ}

theorem distribute_cost (s : Finset E) (x c : E → ℝ) (hc : ∀ i, 0 < c i)
    (hh : ∑ i ∈ s, (if x i = 0 then 0 else (c i)⁻¹) ≤ 1) :
    (∑ i ∈ s, x i)^2 ≤ ∑ i ∈ s, c i * x i^2 := by
  let u i := if x i = 0 then (0:ℝ) else (Real.sqrt (c i))⁻¹
  let v i := Real.sqrt (c i) * x i
  have h₁ (i) : u i * v i = x i := by
    by_cases hi : x i = 0
    · simp [u,v,hi]
    simp only [u,v,ite_eq_right hi,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hc i)).ne']
  have h₂ (i) : u i ^ 2 = if x i = 0 then 0 else (c i)⁻¹ := by
    by_cases hi : x i = 0 <;> simp [u,hi,inv_pow,Real.sq_sqrt (hc i).le]
  have h₃ (i) : v i ^ 2 = c i * x i^2 := by unfold v; rw [mul_pow,Real.sq_sqrt (hc i).le]
  have h := sum_mul_sq_le_sq_mul_sq s u v
  simp only [h₁,h₂,h₃] at h
  exact h.trans (mul_le_of_le_one_left
    (sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)) hh)

def price (a d : ℝ) (p : Prop) := if p then a else d

theorem price_pos (ha : 0 < a) (hd : 0 < d) (p : Prop) : 0 < price a d p := by
  unfold price
  split <;> trivial

theorem cost_budget (s : Finset E) (x : E → ℝ) (p : E → Prop) (hs : s.card ≤ 6)
    (ha : 0 < a) (hd : 0 < d) (hh : a⁻¹ + 6*d⁻¹ ≤ 1)
    (hu : ∀ i ∈ s, ∀ j ∈ s, p i → p j → x i ≠ 0 → x j ≠ 0 → i = j) :
    ∑ i ∈ s, (if x i = 0 then 0 else (price a d (p i))⁻¹) ≤ 1 := by
  let t := s.filter fun i => p i ∧ x i ≠ 0
  have ht : t.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨hj,h₃,h₄⟩ := mem_filter.mp hj
    exact hu i hi j hj h₁ h₃ h₂ h₄
  have e (i : E) :
      (if x i = 0 then 0 else (price a d (p i))⁻¹) ≤
      (if p i ∧ x i ≠ 0 then a⁻¹ else 0) + d⁻¹ := by
    by_cases hi : x i = 0 <;> by_cases hp : p i <;>
      simp [price,hi,hp,(inv_pos.mpr hd).le]
  refine le_trans (sum_le_sum fun i _ => e i) (le_trans ?_ hh)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (by exact_mod_cast ht))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))

variable [Fintype E] [DecidableEq V] {H : E → Finset V} {A : E → V → ℤ}
    {v : V} {t : Time B n → ℝ}

theorem bath_budget [NeZero B] (ha : Linked H A) (he : UnitEnds H A)
    (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (x : E → Stream B n) (c : E → ℝ) (hc : ∀ i, 0 < c i)
    (hh : ∀ j, ∑ e ∈ Thin.incident H v, (if signal (x e) j = 0 then 0 else (c e)⁻¹) ≤ 1) :
    (∏ e ∈ Thin.incident H v, absorb (C^2/(1-w)*c e) (x e)) ≤ bath A w C t v x := by
  let y (j : Time B n) (e : E) := (signal (x e) j : ℝ) * A e v
  have hx (j) : (path A signal v x j : ℝ)^2 ≤
      ∑ e ∈ Thin.incident H v, c e * (signal (x e) j : ℝ)^2 := by
    simp only [path,incident_sum ha,Int.cast_sum,Int.cast_mul]
    refine le_trans (distribute_cost _ (y j) c hc ?_) (le_of_eq ?_)
    · refine le_trans (sum_le_sum fun e _ => ?_) (hh j)
      by_cases hy : signal (x e) j = 0
      · simp [y,hy]
      simp only [ite_eq_right hy]
      split <;> first | exact le_rfl | exact (inv_pos.mpr (hc e)).le
    exact sum_congr rfl fun e h => by simp [y,mul_pow,he _ _ (mem_filter.mp h).2]
  have hm := mean_mono hx
  rw [avg_sum _ (fun e j => c e * (signal (x e) j : ℝ)^2)] at hm
  simp only [meanL] at hm
  simp only [absorb,← Real.exp_sum,sum_neg_distrib,bath,Real.exp_le_exp,neg_le_neg_iff]
  refine (action_upper hw hu ht _).trans ?_
  have := sub_pos.mpr hu
  simp only [energy,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem bath_six [NeZero B] (ha : Linked H A) (he : UnitEnds H A)
    (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (x : E → Stream B n) (hz : (Thin.incident H v).card ≤ 6) :
    (∏ e ∈ Thin.incident H v, absorb (C^2/(1-w)*6) (x e)) ≤ bath A w C t v x := by
  apply bath_budget ha he hw hu ht x (fun _ => 6) (by norm_num)
  intro j
  refine le_trans (sum_le_sum (g:=fun _ => (6:ℝ)⁻¹) fun i _ => ?_) ?_
  · split <;> norm_num
  rw [sum_const,nsmul_eq_mul]
  linarith [show ((Thin.incident H v).card : ℝ) ≤ 6 by exact_mod_cast hz]

omit [DecidableEq V] in
theorem bath_mono [NeZero B] (hw : 0 < w) (hu : w < 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (h : C^2 ≤ L^2) (A : E → V → ℤ)
    (v : V) (x : E → Stream B n) : bath A w L t v x ≤ bath A w C t v x := by
  let z (j) := (path A signal v x j : ℝ)
  have h₀ := action_nn (C:=1) hw hu ht z
  rw [action] at h₀
  simp only [bath,Real.exp_le_exp,neg_le_neg_iff,action]
  exact mul_le_mul_of_nonneg_right (by linarith) (by exact nonneg_of_mul_nonneg_right h₀ (by norm_num))

end Clock

end Phase
end Ohmic
