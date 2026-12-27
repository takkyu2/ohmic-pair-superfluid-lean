module

public import Ohmic.MirrorField
public import Ohmic.MirrorProduct

/-! The cross kernel gives at least the square of a diagonal half trace. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

variable {X V S : Type} {k n : ℕ}

variable [Fintype X]

theorem eval_nonneg {B : X → X → ℝ} (h : PSD B) (f : X → ℝ) :
    0 ≤ ∑ x, ∑ y, B x y * (f x * f y) := by
  have hp := h.nn (∑ x, f x • ket x)
  rw [br_sum] at hp
  simp only [br_smul,br_sum',br_smul',br_kk] at hp
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hp

theorem complex_nonneg {B : X → X → ℝ} (h : PSD B) (f : X → ℂ) :
    (∑ x, (f x).re)^2 ≤ ∑ x, ∑ y, (B x y + 1) * (f x * star (f y)).re := by
  have he (x y : X) : (B x y + 1) * (f x * star (f y)).re =
      B x y * ((f x).re * (f y).re) + B x y * ((f x).im * (f y).im) +
      ((f x).re * (f y).re + (f x).im * (f y).im) := by
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  have hs (p : X → ℝ) : ∑ x, ∑ y, p x * p y = (∑ x, p x)^2 := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  simp only [he,sum_add_distrib,hs (fun x => (f x).re),hs (fun x => (f x).im)]
  linarith only [eval_nonneg h (fun x => (f x).re),eval_nonneg h (fun x => (f x).im),
    sq_nonneg (∑ x, (f x).im)]

variable [Fintype V] [Fintype S] [DecidableEq S]
variable (T : X → Mat S) (K : V → ℝ → ℝ) (Q : V → X → ℝ) (d : X → ℝ)

def diagonal (k : ℕ) (m : S) :=
  ∑ x : Word X k, weight K Q d x * (product T x m m).re

theorem doubled (ht : ∀ c, (T c).IsHermitian) (h : Good n K)
    (hk : k+k ≤ n) (m : S) :
    diagonal T K Q d k m ^ 2 ≤ diagonal T K Q d (k+k) m := by
  let f (z : S) (x : Word X k) := (weight K Q d x:ℂ) * product T x m z
  let B (x y : Word X k) := Real.exp (2*crossing K Q x y) - 1
  let A (z : S) := ∑ x, ∑ y, (B x y + 1) * (f z x * star (f z y)).re
  have hh (z) : (∑ x, (f z x).re)^2 ≤ A z :=
    complex_nonneg (crossing_psd h Q k hk) (f z)
  have he : diagonal T K Q d k m = ∑ x, (f m x).re := by simp [diagonal,f]
  rw [he]
  refine (hh m).trans ((single_le_sum (f:=A)
    (fun z _ => (sq_nonneg _).trans (hh z)) (mem_univ m)).trans_eq ?_)
  unfold A diagonal
  rw [sum_join,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [weight_join,product_join T ht,Matrix.mul_apply,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [f,B,sub_add_cancel,Matrix.conjTranspose_apply,star_mul,Complex.star_def,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

end Ohmic.Mirror
