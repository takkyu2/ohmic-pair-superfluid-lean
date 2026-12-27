module

public import Ohmic.March
public import Ohmic.PlaneDiff

/-! The cross-section potential may be arbitrary and nonnegative. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Slice
open RingChain

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] [DecidableEq I]

theorem gram_of_matrix {D : Type} {T : Mat D ℝ} (ht : T.PosSemidef) :
    PSD (fun x y => T x y) :=
  PSD.of_mat (flip ht) (fun f => ht.submatrix f)

theorem mat_pow_nn {D : Type} [Fintype D] [DecidableEq D] {T : Mat D ℝ}
    (ht : ∀ x y, 0 ≤ T x y) (n : ℕ) (x y : D) : 0 ≤ (T^n) x y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun i _ => mul_nonneg (ih i) (ht _ _)

variable (s : Scale) (χ : Ch X) (u : (I → X) → ℝ)

def step : Mat (I → X) ℝ := Matrix.of fun x y => (u x * u y) * links s χ x y

theorem step_psd : (step s χ u).PosSemidef := ((PSD.rank u).mul (links_psd s χ)).mat id

theorem walk {n : ℕ} (hu : ∀ x, 0 ≤ u x)
    (a : ℂ) (ha : ‖a‖ = 1) (c : I → ℝ) (i : Coord n) (m : ℕ) (hm : m ≤ side n) :
    let T := step s χ u
    (∑ x, loop T x * (linear χ a c (x (i+(m : Coord n))) - linear χ a c (x i))^2) ≤
      (∑ x : Coord n → I → X, loop T x) * (↑m * slack * ∑ j, c j^2) := by
  intro T
  have ht : T.PosSemidef := step_psd s χ u
  have hp : ∀ x y, 0 ≤ T x y := fun x y =>
    mul_nonneg (mul_nonneg (hu x) (hu y)) (links_pos s χ x y).le
  let R := fun x y => (T^(n+3)) x y * (u x*u y)
  have hR : PSD R := (gram_of_matrix (ht.pow _)).mul (PSD.rank u)
  have hr : ∀ x y, 0 ≤ R x y := fun x y =>
    mul_nonneg (mat_pow_nn hp _ x y) (mul_nonneg (hu x) (hu y))
  refine (linear_cost ht (linear χ a c) i m hm).trans ?_
  have ht' (x y : I → X) : (T^(n+3)) x y * T x y = R x y * links s χ x y := by
    change _ * (u x * u y * _) = _ * (u x * u y) * _
    simp only [mul_assoc]
  have h₁ := single (n:=n) ht (fun x y => (linear χ a c y - linear χ a c x)^2)
  have h₂ := single (n:=n) ht (fun _ _ => 1)
  simp only [ht',mul_one] at h₁ h₂
  rw [h₂,show (∑ x : Coord n → I → X, loop T x * difference (linear χ a c) 0 x ^ 2) =
    _ from h₁]
  refine (mul_le_mul_of_nonneg_left (plane_sq s χ a ha hR hr c) (Nat.cast_nonneg m)).trans ?_
  exact le_of_eq (by ring)

end Slice

end Phase
end Ohmic
