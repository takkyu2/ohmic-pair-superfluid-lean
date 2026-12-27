module

public import Ohmic.Scatter

/-! One-edge root integrability and the global domination needed away from regular windows. -/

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

variable {b n : ℕ} {w J T c : ℝ} {t : Time (bins b) n → ℝ}

def single {X : Type} : X ≃ (Unit → X) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := by ext ⟨⟩; rfl

theorem scalar_bound (h : Warm b n J T w t) (hw : w ≤ 1/2) (hc : 2 * strength b ^ 2 ≤ c)
    {J' : ℝ} (hj : 0 < J') (hu : J' ≤ 2*J) :
    ∑ x : Stream (bins b) n, weight (strength b) J' x * absorb c x ≤ envelope T := by
  let _ : NeZero b := ⟨h.scale.pos.ne'⟩
  let A : Unit → Unit → ℤ := fun _ _ => 1
  have hd (e : Unit) (m : Mark) : inc A e m ≠ 0 := fun he =>
    diff_ne m (by simpa [inc,A] using congrFun he ())
  have hm : 12 * (Fintype.card Unit:ℝ) * J' ≤ T := by
    simp only [Fintype.card_unit,Nat.cast_one,mul_one]
    linarith [h.room,h.j]
  have hv := thermal_mass h.scale hj hm hd h.low h.high h.time
  let f := damped (inc A) w (strength b) J' t
  let e : Stream (bins b) n ≃ Record Unit (bins b) n := single.trans pack
  have hh : ∑ y, f (e y) ≤ envelope T := by
    rw [e.sum_comp]
    refine le_trans (le_of_eq ?_) hv
    exact sum_congr (by ext; simp) fun _ _ => rfl
  refine le_trans (sum_le_sum fun y _ => ?_) hh
  change _ ≤ damped (inc A) w (strength b) J' t (pack (single y))
  rw [damped_pack]
  have he : path A signal () (single y) = signal y := by
    funext a
    simp [path,A,single]
  simp only [Tensor.law,Fintype.prod_unique,bath,he]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    ((action_upper h.low h.high h.time _).trans ?_))) (weight_nn h.scale.cp.le hj.le _)
  apply mul_le_mul_of_nonneg_right _ (energy_nn y)
  refine le_trans ?_ hc
  rw [div_le_iff₀ (sub_pos.mpr h.high)]
  nlinarith only [mul_nonneg (sq_nonneg (strength b)) (sub_nonneg.mpr hw)]

def modest {B n : ℕ} (b : ℕ) (x : Stream B n) := absorb (12 * strength b ^ 2) x

theorem root_bound (h : Warm b n J T w t) (hw : w ≤ 1/2)
    {f : Stream (bins b) n → ℝ} (hf : ∀ x, f x ≤ modest b x) :
    ∑ y, weight (strength b) J y * Real.sqrt (f y) ≤ envelope T := by
  have hv := scalar_bound (c:=6*strength b ^ 2) h hw
    (by nlinarith [sq_nonneg (strength b)]) h.j (by linarith [h.j])
  refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
    (weight_nn h.scale.cp.le h.j.le _)) hv
  rw [Real.sqrt_le_iff]
  refine ⟨(absorb_pos ..).le,(hf y).trans_eq ?_⟩
  rw [modest,absorb,absorb,sq (Real.exp _),← Real.exp_add]
  congr 1
  ring

theorem tail_bound (h : Warm b n J T w t) (hw : w ≤ 1/2) (K : ℕ) :
    ∑ y : Stream (bins b) n, weight (strength b) J y *
      (modest b y * bit (K ≤ visits y)) ≤ envelope T / 2^K := by
  have hv := scalar_bound (c:=12*strength b ^ 2) h hw
    (by nlinarith [sq_nonneg (strength b)]) (by linarith [h.j] : 0 < 2*J) le_rfl
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (sum_le_sum fun y _ => ?_) hv
  rw [tilt]
  have hn := weight_nn (n:=n) h.scale.cp.le h.j.le y
  have ha := absorb_pos (12 * strength b ^ 2) y
  by_cases he : K ≤ visits y
  · rw [bit_true he,mul_one,modest,mul_comm _ ((2:ℝ)^K),mul_assoc ((2:ℝ)^visits y)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he)
      (mul_nonneg hn ha.le)
  rw [bit_false he,mul_zero,mul_zero,zero_mul]
  positivity

variable {V E Ω : Type} [Fintype E] [DecidableEq V] {A : E → V → ℤ} {H : E → Finset V}

theorem dominated (h : Warm b n J T w t) (hw : w ≤ 1/2)
    (ha : Linked H A) (he : UnitEnds H A)
    (v : V) (hz : (Thin.incident H v).card ≤ 6)
    {π : Ω → Stream (bins b) n} {g : Ω → ℝ} (hn : ∀ y, 0 ≤ g y)
    (hg : ∀ y, g y ≤ modest b (π y)) (x : E → Ω) :
    ∏ e ∈ Thin.incident H v, g (x e) ≤ bath A w (strength b) t v (π ∘ x) := by
  let _ : NeZero b := ⟨h.scale.pos.ne'⟩
  refine le_trans (prod_le_prod₀ (fun i _ => hn _) fun e _ => (hg _).trans (absorb_anti ?_ _))
    (bath_six ha he h.low h.high h.time (π ∘ x) hz)
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr h.high)]
  nlinarith only [mul_nonneg (sq_nonneg (strength b)) (sub_nonneg.mpr hw)]

end Clock

end Phase
end Ohmic
