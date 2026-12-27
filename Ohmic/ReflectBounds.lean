module

public import Ohmic.ReflectJump

/-! Uniform bounds on the simultaneous-hop error. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Reflection

open Classical

open Net Flow Laplace Spin

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω} {J : V → V → ℝ} {t z : ℝ}

variable (r : V → Source Ω)

theorem cross_control (h : ∀ i j, J i j = J j i) :
    (cross r J).Control (Spin.scale (cross r J).B) := by
  refine control _ (fun i j => ?_) (fun _ => point_nn ..)
  simp only [cross,h i.1 j.1,h i.2 j.2]

theorem wide_control (h : ∀ i j, J i j = J j i) (t : ℝ) (s : NNReal) :
    (wide r J t s).Control (Spin.scale (wide r J t s).B) := by
  refine control _ (fun i j => ?_) (fun _ => point_nn ..)
  simp only [wide,(twin_control r h).sym i j,(cross_control r h).sym i j]

theorem kinetic_eq (J : V → V → ℝ) (t : ℝ) (s : NNReal) (v w : Family (V × V) b) :
    (wide r J t s).kinetic v w =
      (twin r J).kinetic v w + τ s*t*(cross r J).kinetic v w := by
  simp only [Spin.kinetic,wide,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem wide_corr (J : V → V → ℝ) (t : ℝ) (s : NNReal) (v : Family (V × V) b) :
    ip v ((wide r J t s).step b t 0 s v) =
      ip v ((twin r J).step b t 0 s v) +
      (τ s*t)^2 * (cross r J).kinetic ((twin r J).diag b 0 s v) ((twin r J).diag b 0 s v) := by
  rw [step_eq,step_eq,kinetic_eq]
  rw [show (wide r J t s).diag b 0 s = (twin r J).diag b 0 s from rfl]
  ring


def residual (J : V → V → ℝ) := Spin.scale (cross r J).B

theorem residual_nn (J : V → V → ℝ) : 0 ≤ residual r J :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem wide_nn (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t) {s : NNReal}
    (hs : τ s*t*Spin.scale (pairNet J).B + (τ s*t)^2*residual r J ≤ 1) (v : Family (V × V) b) :
    0 ≤ ip v ((wide r J t s).step b t 0 s v) := by
  let u := (twin r J).diag b 0 s v
  have hk := mul_le_mul_of_nonneg_left ((twin_control r h).neg_kin_le u)
    (mul_nonneg (τ_nn s) ht)
  have hm := mul_le_mul_of_nonneg_left ((cross_control r h).neg_kin_le u) (sq_nonneg (τ s*t))
  rw [wide_corr,step_eq]
  unfold residual at hs
  linarith only [hk,hm,mul_le_mul_of_nonneg_right hs (size_nn u)]

def growth (J : V → V → ℝ) (b : Reservoir Ω) (t : ℝ) (s : NNReal) :=
  1 - τ s * (twin r J).bottom b t 0 + (τ s*t)^2*residual r J

theorem growth_bound (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t)
    (he : (twin r J).bottom b t 0 ≤ 0) (s : NNReal) (v : Family (V × V) b) :
    ip v ((wide r J t s).step b t 0 s v) ≤ growth r J b t s * size v := by
  let u := (twin r J).diag b 0 s v
  have hn : size u ≤ size v := Finset.sum_le_sum fun i _ =>
    Flow.contraction ((twin r J).r i) s (mul_nonneg (le_refl 0) ((twin_control r h).cost i)) (v i)
  rw [wide_corr,growth,add_mul]
  apply add_le_add (step_upper (twin_control r h) ht le_rfl he s v)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((cross_control r h).kin_le u).trans
    (mul_le_mul_of_nonneg_left hn (residual_nn r J))) (sq_nonneg _)

end Ohmic.Fock.Reflection
