module

public import Ohmic.Radial

/-! Uniform upper and lower action bounds for a single site, with the continuum spectral integral. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {I V X : Type} [Fintype I] [Fintype V] [Fintype X]

theorem avg_add (f g : I → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean,sum_add_distrib,mul_add]

theorem avg_sub (f g : I → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp [mean,sum_sub_distrib,mul_sub]

theorem avg_comm (f : I → X → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_pair (f : I × X → ℝ) :
    mean f = mean (fun i => mean (fun x => f (i,x))) := by
  rw [mean_prod,avg_comm]

theorem avg_upper [Nonempty I] {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    mean f ≤ c := (mean_mono (q:=fun _ => c) h).trans_eq (mean_const _)

theorem avg_square [Nonempty I] (z : I → ℝ) :
    mean (fun i => mean (fun j => (z i - z j)^2)) =
      2 * (mean (fun i => z i ^ 2) - mean z ^ 2) := by
  simp only [sub_sq,avg_add,avg_sub,mean_const,meanL,meanR]
  ring

theorem avg_exp [Nonempty I] (f : I → ℝ) :
    Real.exp (mean f) ≤ mean (fun i => Real.exp (f i)) := by
  have hh (i : I) := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f i - mean f))
    (Real.exp_pos (mean f)).le
  have h := mean_mono hh
  simp only [← Real.exp_add,sub_add_cancel,meanR,avg_add,avg_sub,mean_const,
    sub_self,zero_add,one_mul] at h
  exact h

/-- A single-site thermal influence action, with its counterterm included.
The time argument is normalized to unit period. -/
def action (w C : ℝ) (t : I → ℝ) (z : I → ℝ) :=
  C^2 / 2 * mean fun i => mean fun j => profile w (t i) (t j) * (z i - z j) ^ 2

def line (z : I → V → ℤ) (v : V) (i : I) := (z i v : ℝ)

variable [Nonempty I] {w C : ℝ} {t : I → ℝ}

omit [Fintype I] [Nonempty I] in
theorem low (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (i j : I) :
    1/2 ≤ profile w (t i) (t j) :=
  le_trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    (profile_bound hw hu (ht i) (ht j)).1

theorem action_nn (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (z : I → ℝ) : 0 ≤ action w C t z :=
  mul_nonneg (by positivity) (mean_lower fun i => mean_lower fun j =>
    mul_nonneg (by linarith [low hw hu ht i j]) (sq_nonneg _))

omit [Nonempty I] in
theorem action_shift (w C : ℝ) (t z : I → ℝ) (c : ℝ) :
    action w C t (fun i => c + z i) = action w C t z := by
  simp only [action,add_sub_add_left_eq_sub]

theorem action_upper (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (z : I → ℝ) :
    action w C t z ≤ C^2 / (1-w) * mean (fun i => z i ^ 2) := by
  have h := mean_mono fun i => mean_mono fun j =>
    mul_le_mul_of_nonneg_right (profile_bound hw hu (ht i) (ht j)).2 (sq_nonneg (z i - z j))
  simp only [meanL,avg_square] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C^2/2)).trans ?_
  have := sub_pos.mpr hu
  have hh : 0 ≤ C^2 / (1-w) * mean z ^ 2 := by positivity
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

omit [Nonempty I] in
theorem action_lower (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (z : I → ℝ) :
    C^2 / 4 * mean (fun i => mean (fun j => (z i - z j) ^ 2)) ≤ action w C t z := by
  have h := mean_mono fun i => mean_mono fun j =>
    mul_le_mul_of_nonneg_right (low hw hu ht i j) (sq_nonneg (z i - z j))
  simp only [meanL] at h
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C^2/2))

end Clock

end Phase
end Ohmic
