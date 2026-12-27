module

public import Ohmic.HardTurn

/-! Bond diagonal changes and the exact off-diagonal gain on a rotated bond. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {i j k l : V} {f : Basis V n → ℝ}

namespace Angle
variable (a : Angle)

theorem diag_turn (hi : Fixed f i) (j k l : V) :
    diag (a.turn i j f) k l = diag f k l +
      a.v^2*∑ x, different x i j*(different (both x i j) k l-different x k l)*f x^2 := by
  simp only [diag,sq]
  rw [a.weighted (f:=f) (g:=f) hi j (fun x => different x k l),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem diag_away (hi : Fixed f i) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    diag (a.turn i j f) k l = diag f k l := by
  simp [a.diag_turn hi,diff_else _ hki hkj hli hlj]

theorem diag_bound (hi : Fixed f i) (j k l : V) :
    diag f k l - a.v^2 * diag f i j ≤ diag (a.turn i j f) k l := by
  rw [a.diag_turn hi,sub_eq_add_neg,← mul_neg]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [diag,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hh : -1 ≤ different (both x i j) k l - different x k l := by
    linarith only [(diff_range (both x i j) k l).1,(diff_range x k l).2]
  simpa using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (diff_range x i j).1) (sq_nonneg (f x))

theorem move_away (hi : Fixed f i) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    move (a.turn i j f) k l = move f k l := by
  let g := fun x => f (both x k l)
  have hh (x y : Basis V n) (hx : f x ≠ 0) (hy : g y ≠ 0) :
      x.val true i = y.val true i := by
    simpa only [both_val,Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm] using
      hi x (both y k l) hx hy
  have he (x) : a.turn i j f (both x k l) = a.turn i j g x := by
    simp only [turn,g,both_val,Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm,
      Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm,moves_commute _ hki hkj hli hlj]
  unfold move
  simp only [he]
  rw [a.weighted (f:=f) (g:=g) hh j (fun x => different x k l)]
  simp [g,diff_else _ hki hkj hli hlj]

theorem move_selected (hi : Fixed f i) (j : V) :
    move (a.turn i j f) i j = 2*a.c*a.v*diag f i j := by
  have h (x) :
      different x i j * (a.turn i j f x * a.turn i j f (both x i j)) =
      a.c*a.v * (different x i j*f x^2 + different (both x i j) i j * f (both x i j)^2) := by
    by_cases he : x.val true i = x.val true j
    · rw [diff_both]; simp [different,he]
    have hx := hi.no_cross x j
    simp only [different,ite_eq_right he,one_mul] at hx
    simp only [different,turn,both_val,Equiv.swap_apply_left,
      Equiv.swap_apply_right,ite_eq_right he,ite_eq_right (Ne.symm he),both_back]
    linear_combination (a.c^2+a.v^2)*hx
  simp only [move,h,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [reindex (fun x => different x i j * f x^2) i j,diag]
  ring

theorem selected (hi : Fixed f i) (j : V) :
    bond (a.turn i j f) i j = bond f i j + 2*a.c*a.v*diag f i j := by
  simp [bond,a.diag_turn hi,diff_both,a.move_selected hi,hi.no_move]

end Angle

end Ohmic.Fock.Hard
