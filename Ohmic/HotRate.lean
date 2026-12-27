module

public import Ohmic.HotBase

/-! Tilting the four possible marks at each edge clock has a uniform exponential bound. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {m : Matter}

def dilute (m : Matter) := 4 * intensity m * cap ^ 2 ≤ 1/2

theorem edge_sum (v : ℝ) (B n : ℕ) :
    (∑ x : Stream B n, v ^ visits x) = (1+4*v)^(B*n) := by
  have hw : ∑ u : Word Slot n, v^(∑ i, deg (u i)) = (1+4*v)^n := by
    have hh : ∑ i : Option Mark, v ^ deg i = 1+4*v := by
      simp [Fintype.sum_option,deg]
    simp only [← Finset.prod_pow_eq_pow_sum,← Fintype.prod_sum (fun (_ : Fin n) i => v ^ deg i),
      hh,prod_const,card_univ,Fintype.card_fin]
  have he (x : Stream B n) : v ^ visits x = ∏ i, v^(∑ j, deg (x i j)) :=
    (prod_pow_eq_pow_sum ..).symm
  simp only [he,← Fintype.prod_sum (fun (_ : Fin B) (u : Word Slot n) => v^(∑ i, deg (u i))),
    hw, prod_const, card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm n]

theorem edge_tilt (h : m.Proper) (hd : dilute m) (n : ℕ) :
    (∑ x : Tape m.b n, bare m.b m.J x * (cap ^ visits x)^2) ≤ 2 := by
  have hu : 0 ≤ jump m.b n m.J := by
    have hp := h.jump
    unfold jump rate cell strong strength
    positivity
  let v := jump m.b n m.J * cap ^ 2
  have hv : 0 ≤ v := mul_nonneg hu (sq_nonneg _)
  have he (x : Tape m.b n) : bare m.b m.J x * (cap ^ visits x)^2 = v^visits x := by
    rw [bare_eq,← pow_mul,Nat.mul_comm, pow_mul,← mul_pow]
  simp only [he,edge_sum]
  refine (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4*v)] :
    1+4*v ≤ Real.exp (4*v)) (bins m.b*n)).trans ?_
  rw [← Real.exp_nat_mul]
  have hl : ((bins m.b*n:ℕ):ℝ)*(4*v) ≤ 1/2 := by
    rw [show ((bins m.b*n:ℕ):ℝ)*(4*v) = 4 * intensityAt m n * cap^2 by
      unfold v intensityAt; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (intensity_bound h n).2
      (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)).trans hd
  refine (Real.exp_le_exp.mpr hl).trans ?_
  have he' : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_lt_three]

end Ohmic.Phase.Clock.Dyson.Hot
