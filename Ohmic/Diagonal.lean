module

public import Ohmic.Cover

/-! Pointwise quadratic well bounds and the two-species normalizer. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

variable {B n : ℕ} [NeZero B] (d : Well)

def diagonal (N : Numbers B n) :=
  Real.exp (-(mean fun a => d.shape (N true a) (N false a)))

omit [NeZero B] in
theorem diagonal_rev (N : Numbers B n) : d.diagonal (reverseN N) = d.diagonal N := by
  unfold diagonal reverseN
  rw [mean_perm _ (fun a => d.shape (N true a) (N false a))]

omit [NeZero B] in
theorem diagonal_pos (N : Numbers B n) : 0 < d.diagonal N := Real.exp_pos _

def double (γ : ℝ) (D : ℕ) (m : Minima) :=
  upper γ (m.1 + D) * upper γ (m.2 + D)

theorem double_pos (γ : ℝ) (D) (m) : 0 < double γ D m :=
  mul_pos (upper_pos ..) (upper_pos ..)

theorem double_sum (γ : ℝ) (H D : ℕ) :
    ∑ m ∈ space H, double γ D m = (∑ i ∈ range H, upper γ (i+D))^2 := by
  simp only [space,double,sum_product,sq,Finset.sum_mul_sum]

theorem double_le {γ : ℝ} (hg : 0 < γ) (H : ℕ) :
    ∑ m ∈ space H, double γ 0 m ≤ denom γ ^ 2 := by
  rw [double_sum]
  simpa only [Nat.add_zero] using pow_le_pow_left₀
    (sum_nonneg fun _ _ => (upper_pos ..).le) (upper_part hg H) 2

theorem below_curve (m : ℕ) {x : ℝ} (hx : (m:ℝ) ≤ x) :
    ((m-1:ℕ):ℝ)^2 ≤ (x-1)^2 := by
  cases m with
  | zero => simpa using sq_nonneg (x-1)
  | succ m =>
    simp only [Nat.cast_add,Nat.cast_one,Nat.succ_sub_one] at hx ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem above_curve (m D : ℕ) {x : ℝ} (hx : (m:ℝ) ≤ x) (hu : x ≤ (m:ℝ)+D) :
    (x-1)^2 ≤ ((m+(D+2)-1:ℕ):ℝ)^2 := by
  rw [show m+(D+2)-1 = m+D+1 by omega]
  push_cast
  have hh : 0 ≤ (m:ℝ) := by positivity
  have : 0 ≤ (D:ℝ) := by positivity
  nlinarith [mul_nonneg (show 0 ≤ m + (D:ℝ) + 1 - (x-1) by linarith)
    (show 0 ≤ m + (D:ℝ) + 1 + (x-1) by linarith)]

end Well

end Clock

end Phase
end Ohmic
