module

public import Ohmic.Dressing

/-! Pay a regular error on the central star alone and an exceptional error on the full local diagram. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E Ω : Type} [DecidableEq E] [Fintype E] [Fintype Ω] [Nonempty Ω]
    {s t : Finset E} {A F G P : (E → Ω) → ℝ} {c M δ : ℝ}

omit [Nonempty Ω] in
theorem avgParts (f g : (E → Ω) → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by simp [mean,sum_add_distrib,mul_add]

theorem outside_sq (hA : Uses t A) (hd : Disjoint t s)
    (hn : ∀ y, 0 ≤ F y) (hf : ∀ x, smooth s F x ≤ c) (hc : 0 ≤ c)
    (hg : ∀ x, A x ^ 2 * (F x * G x ^ 2) ≤ P x) :
    mean (fun x => smooth s (fun y => A y * (F y * G y)) x ^ 2) ≤ c * mean P := by
  rw [← smooth_mean s P,← meanL]
  apply mean_mono
  intro x
  rw [pull_left hA hd,mul_pow]
  have hh := mul_le_mul_of_nonneg_left (square_paid s F G hn x) (sq_nonneg (A x))
  have hw : Uses t (fun y => A y ^ 2) := fun a b he => congrArg (· ^ 2) (hA a b he)
  have he := smooth_mono s hg x
  rw [pull_left hw hd] at he
  refine hh.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (hf x) he (mul_nonneg (sq_nonneg _) (smooth_nn s
    (fun y => mul_nonneg (hn y) (sq_nonneg _)) x)) hc

theorem split_payment (hA : Uses t A) (hd : Disjoint t s) (hn : ∀ y, 0 ≤ F y)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hf : ∀ x, smooth s F x ≤ M)
    (hg : ∀ x, A x ^ 2 * (F x * G x ^ 2) ≤ P x) (hp : mean P ≤ M)
    (bad : (E → Ω) → Prop)
    (hgood : ∀ x, smooth s (fun y => F y * bit (¬ bad y)) x ≤ δ)
    (hbad : mean (fun y => P y * bit (bad y)) ≤ δ) :
    rms (smooth s (fun y => A y * (F y * G y))) ^ 2 ≤ 4*M*δ := by
  let H (a : Prop) (x : E → Ω) := A x * (F x * bit a * G x)
  have h₁ := outside_sq (G:=G) (P:=P) hA hd
    (fun y => mul_nonneg (hn y) (bit_nn (¬ bad y))) hgood hδ
    (fun x => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hn _) (bit_le _)) (sq_nonneg _)) (sq_nonneg _)) (hg x))
  have h₂ := outside_sq (G:=G) (P:=fun y => P y * bit (bad y)) hA hd
    (fun y => mul_nonneg (hn y) (bit_nn (bad y)))
    (fun x => (smooth_mono s (fun y => mul_le_of_le_one_right (hn y) (bit_le (bad y))) x).trans
      (hf x)) hM (fun x => by
        convert mul_le_mul_of_nonneg_right (hg x) (bit_nn (bad x)) using 1
        ring)
  have he : (fun y => A y * (F y * G y)) =
      fun y => H (¬ bad y) y + H (bad y) y := by
    ext y
    by_cases hy : bad y <;> simp [H,bit,hy]
  rw [he,rms_sq]
  simp only [smooth_add]
  have h₃ (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]
  refine (mean_mono fun i => h₃ _ _).trans ?_
  simp only [H,avgParts,meanL]
  linarith only [h₁.trans (mul_le_mul_of_nonneg_left hp hδ),
    h₂.trans (mul_le_mul_of_nonneg_left hbad hM)]

end Tensor

end Phase
end Ohmic
