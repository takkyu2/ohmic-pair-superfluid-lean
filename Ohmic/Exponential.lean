module

public import Ohmic.SquareCost

/-! The Laplace transform on a fixed current sector, bounded via the finite angular mesh. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V X Y : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X] [Fintype Y] {m : Matter} {c : Scheme m} {q ρ : ℝ}
    {k n : ℕ} {H : E → Finset V} {A : E → V → ℤ}

def work (s : Bool) (u : E → ℝ) (z : Current E) := ∑ e, u e * (axial s z e:ℝ)

theorem work_bound (s : Bool) (u : E → ℝ) (a : Events E) :
    |work s u (j a)| ≤ (a.1:ℝ) * (2 * ∑ e, |u e|) := by
  rw [work,← mul_assoc,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  have h : |(axial s (j a) e:ℝ)| ≤ 2 * (a.1:ℝ) := by exact_mod_cast axial_bound s a.2 e
  rw [abs_mul,mul_comm (a.1:ℝ),mul_comm _ |u e|]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem work_test (s : Bool) (u : E → ℝ) :
    observable (fun z => Real.exp (work s u z)) := by
  refine ⟨1,Real.exp (2 * ∑ e, |u e|),zero_le_one,(Real.exp_pos _).le,fun a => ?_⟩
  rw [abs_of_pos (Real.exp_pos _),one_mul,← Real.exp_nat_mul,Real.exp_le_exp]
  exact (le_abs_self _).trans (work_bound s u a)

theorem project_complex {w : Y → ℝ} {χ : Y → Ch X} {g : X → ℂ}
    (he : ∀ x, g x = ∑ y, (w y:ℂ) * χ y x) (hn : ∀ y, 0 ≤ w y)
    (ψ : Ch X) (F : Y → Prop) (hf : ∀ y, F y → χ y * ψ = 1) :
    ∑ y, w y * bit (F y) ≤ mean (fun x => ‖g x‖) := by
  have hh := Phase.avg_sum (fun y => (w y:ℂ)) (fun y => χ y * ψ) (hasSum_fintype _).summable
  simp only [mul_apply,← mul_assoc,tsum_fintype,← sum_mul,← he] at hh
  have hg := congrArg Complex.re hh
  simp only [avg_re,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re] at hg
  refine le_trans (b:=∑ y, w y * bit (χ y * ψ = 1))
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bit_mono (hf y)) (hn y)) ?_
  rw [← hg]
  exact mean_mono fun x => (Complex.re_le_norm (g x * ψ x)).trans_eq
    (by rw [norm_mul,AddChar.norm_apply,mul_one])

theorem zero_norm (ht : c.Fine k n) (hw : Wires H A) (ξ ζ : E → Ch X)
    (hx : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (x : X) (s : Bool) :
    ‖generator H A m n ξ ζ x s 0‖ = m.angle H A n ξ ζ x := by
  have hh := conjugate_generator H A m n ξ ζ x s 0
  simp only [Pi.zero_apply,Complex.ofReal_zero,neg_zero,← Pi.zero_def] at hh
  have hi := congrArg Complex.im hh
  rw [Complex.star_def,Complex.conj_im] at hi
  have he : generator H A m n ξ ζ x s 0 = (m.angle H A n ξ ζ x:ℂ) := by
    apply Complex.ext
    · exact generator_zero ..
    rw [Complex.ofReal_im]
    linarith
  rw [he,Complex.norm_real,Real.norm_of_nonneg (angle_positive ht hw ξ ζ hx x).le]

end Clock.Dyson

end Phase
end Ohmic
