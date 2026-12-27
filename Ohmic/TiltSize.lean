module

public import Ohmic.Guard

/-! A uniform complex perturbation of a common or relative current is absorbed by the larger hop rate. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E : Type} {B n k : ℕ}

def channel (s : Bool) (r : Bool → ℤ) := r true + orient s * r false

def axial (s : Bool) (z : Current E) (e : E) := channel s (z e)

theorem channel_bound (s : Bool) (x : Stream B n) :
    |channel s (fun σ => flux σ x)| ≤ 2 * (visits x:ℤ) := by
  have h₁ := abs_flux true x
  have h₂ := abs_flux false x
  refine (abs_add_le _ _).trans ?_
  cases s <;> simp [orient] <;> omega

theorem axial_bound [DecidableEq E] (s : Bool) (l : Listing E k) (e : E) :
    |axial s (current l) e| ≤ 2 * (k:ℤ) := by
  have h₁ := abs_current l e true
  have h₂ := abs_current l e false
  unfold axial channel
  refine (abs_add_le _ _).trans ?_
  cases s <;> simp [orient] <;> omega

theorem exp_major (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (Complex.re_le_norm z)

theorem exp_minus_one (z : ℂ) : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  have hh := Real.one_le_exp (norm_nonneg z)
  rcases le_total ‖z‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_le h).trans (le_mul_of_one_le_right (by positivity) hh)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  nlinarith [exp_major z,Real.exp_pos ‖z‖]

def edgeRadius (T ρ : ℝ) := ρ / (8 * envelope T)

theorem env_one (T : ℝ) : 1 ≤ envelope T :=
  Real.one_le_exp (by positivity)

theorem radius_positive (T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < edgeRadius T ρ :=
  div_pos hρ (mul_pos (by norm_num) (Real.exp_pos _))

theorem radius_le (T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : edgeRadius T ρ ≤ ρ :=
  div_le_self hρ.le (by linarith [env_one T])

variable {ρ T : ℝ} {z : ℂ} {a : ℤ} {N : ℕ}

theorem small_arg (ha : |a| ≤ 2 * (N:ℤ)) (hz : ‖z‖ ≤ edgeRadius T ρ) :
    ‖z * (a:ℂ)‖ ≤ edgeRadius T ρ * (2*(N:ℝ)) := by
  have he : |(a:ℝ)| ≤ 2 * (N:ℝ) := by exact_mod_cast ha
  rw [norm_mul,show (a:ℂ) = ((a:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hz he (abs_nonneg _) ((norm_nonneg _).trans hz)

theorem small_rate (hρ : 0 < ρ) (ha : |a| ≤ 2 * (N:ℤ)) (hz : ‖z‖ ≤ edgeRadius T ρ) :
    ‖Complex.exp (z * a)‖ ≤ Real.exp (4*ρ*N) := by
  refine (exp_major _).trans (Real.exp_le_exp.mpr ((small_arg ha hz).trans ?_))
  nlinarith only [mul_le_mul_of_nonneg_right (radius_le T hρ) (Nat.cast_nonneg (α:=ℝ) N),
    mul_nonneg hρ.le (Nat.cast_nonneg (α:=ℝ) N)]

theorem small_shift (hρ : 0 < ρ) (ha : |a| ≤ 2 * (N:ℤ)) (hz : ‖z‖ ≤ edgeRadius T ρ) :
    ‖Complex.exp (z * a) - 1‖ ≤ Real.exp (4*ρ*N) / (4*envelope T) := by
  have h := small_arg ha hz
  have h₁ : ‖z * (a:ℂ)‖ ≤ 2*ρ*N := h.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (radius_le T hρ) (Nat.cast_nonneg (α:=ℝ) N)])
  have he : 0 < envelope T := Real.exp_pos _
  have h₂ : 2 * ‖z * (a:ℂ)‖ ≤ Real.exp (2*ρ*N) / (4*envelope T) := by
    rw [edgeRadius] at h
    have ht : 0 < envelope T := he
    field_simp at h ⊢
    linarith [Real.add_one_le_exp (ρ*2*N)]
  refine (exp_minus_one _).trans ((mul_le_mul h₂ (Real.exp_le_exp.mpr h₁)
    (Real.exp_pos _).le (by positivity)).trans_eq ?_)
  rw [div_mul_eq_mul_div,← Real.exp_add,show 2*ρ*N+2*ρ*N = 4*ρ*N by ring]

end Clock.Dyson

end Phase
end Ohmic
