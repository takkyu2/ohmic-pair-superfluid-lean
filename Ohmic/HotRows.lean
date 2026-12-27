module

public import Ohmic.HotTail
public import Ohmic.BosePhase

/-! Uniform summability at high temperature in both dimensions, with the diagonal omitted. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {n : ℕ} {m : Matter}

theorem sum2 (x : Site n) :
    ∑ y : Site n, (1/2:ℝ) ^ distance coord x y ≤ 9 := by
  have he (y : Site n) :
      (1/2:ℝ) ^ distance coord x y = radial x.1 y.1 * radial x.2 y.2 := by
    simp [distance,coord,pow_add,radial,mul_comm]
  simp only [he,Fintype.sum_prod_type,← mul_sum,← sum_mul]
  exact (mul_le_mul (radial_bound _) (radial_bound _)
    (sum_nonneg fun _ _ => by unfold radial; positivity) (by norm_num)).trans (by norm_num)

theorem sum3 (x : Cube.Vertex n) :
    ∑ y : Cube.Vertex n, (1/2:ℝ) ^ distance xyz x y ≤ 27 := by
  have he (y : Cube.Vertex n) :
      (1/2:ℝ) ^ distance xyz x y = radial x.1 y.1 * (radial x.2.1 y.2.1 * radial x.2.2 y.2.2) := by
    simp [distance,xyz,Fintype.sum_option,pow_add,radial,mul_comm]
  simp only [he,Fintype.sum_prod_type,← mul_sum,← sum_mul]
  have hn (x : Coord n) : 0 ≤ ∑ y, radial x y := sum_nonneg fun _ _ => by unfold radial; positivity
  exact (mul_le_mul (radial_bound _) (mul_le_mul (radial_bound _) (radial_bound _)
    (hn _) (by norm_num)) (mul_nonneg (hn _) (hn _)) (by norm_num)).trans (by norm_num)

open Micro

theorem row2 (h : warm m) (x : Site n) :
    planeRow m n x ≤ 36 := by
  have hp (y : Site n) := (decay h (plane_wires n) (pair_test x y) ((plane_axes n).hop x)
    (show distance coord x x + distance coord x y ≤ distance coord x y by rw [distance_self,zero_add])).2
  unfold planeRow
  refine (sum_le_sum (s:=univ) (g:=fun y => 4 * (1/2:ℝ) ^ distance coord x y) (fun y _ => ?_)).trans ?_
  · split
    · positivity
    exact hp y
  rw [← mul_sum]
  linarith only [sum2 x]

theorem row3 (h : warm m) (x : Cube.Vertex n) :
    (∑ y, if y=x then 0 else pairCorr (solidB n) (solidA n) m x y) ≤ 108 := by
  have hp (y : Cube.Vertex n) := (decay h (solid_wires n) (pair_test x y) ((solid_axes n).hop x)
    (show distance xyz x x + distance xyz x y ≤ distance xyz x y by rw [distance_self,zero_add])).2
  refine (sum_le_sum (s:=univ) (g:=fun y => 4 * (1/2:ℝ) ^ distance xyz x y) (fun y _ => ?_)).trans ?_
  · split
    · positivity
    exact hp y
  rw [← mul_sum]
  linarith only [sum3 x]

end Ohmic.Phase.Clock.Dyson.Hot
