module

public import Ohmic.HardResponse

/-! Loss on incident edges, with one charge per changed endpoint. -/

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

theorem floor_turn (h : ∀ x, 0 ≤ f x) (x : Basis V n) (i j : V) :
    a.c * f x ≤ a.turn i j f x := by
  unfold turn
  split
  · exact mul_le_of_le_one_left (h x) a.c_le
  exact le_add_of_nonneg_right (mul_nonneg a.hv (h _))

theorem damp (hf : Pure f) (hij : i ≠ j) (hil : i ≠ l) :
    a.c * move f j l ≤ move (a.turn i j f) j l := by
  rw [move,move,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : x.val true j = x.val true l
  · simp [different,h]
  rw [different,ite_eq_right h,one_mul,one_mul]
  by_cases hx : x.val true i = x.val true j
  · rw [show a.turn i j f x = f x from ite_eq_left hx,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (a.floor_turn hf.1 _ _ _) (hf.1 _)
  have ht : x.val true i = x.val true l := by
    revert h hx
    cases x.val true i <;> cases x.val true j <;> cases x.val true l <;> simp
  have hy : (both x j l).val true i = (both x j l).val true j := by
    rw [both_val,both_val,Equiv.swap_apply_of_ne_of_ne hij hil,Equiv.swap_apply_left,ht]
  rw [show a.turn i j f (both x j l) = f (both x j l) from ite_eq_left hy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.floor_turn hf.1 _ _ _) (hf.1 _)

def credit (i j : V) (D b : ℝ) (k l : V) :=
  if k=i then (if l=j then a.c*a.v*D else -(a.v^2*D)) else
  if k=j then (if l=i then a.c*a.v*D else -(a.v^2*D)-(1-a.c)*b) else 0

variable {b : ℝ}

theorem anchored (hi : Fixed f i) (hf : Pure f) (hjl : j ≠ l) (hil : i ≠ l) (b : ℝ) :
    bond f i l + a.credit i j (diag f i j) b i l + a.credit i j (diag f i j) b l i ≤
      bond (a.turn i j f) i l := by
  simp only [bond,credit,ite_eq_right hjl.symm,ite_eq_right hil.symm,ite_true,
    hi.no_move]
  linarith only [a.diag_bound hi j i l,move_nn (a.turn_pure hf i j).1 i l]

theorem incident (hi : Fixed f i) (hf : Pure f) (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (hb : move f j l ≤ b) :
    bond f j l + a.credit i j (diag f i j) b j l + a.credit i j (diag f i j) b l j ≤
      bond (a.turn i j f) j l := by
  simp only [bond,credit,ite_eq_right hij.symm,ite_eq_right hil.symm,ite_eq_right hjl.symm,
    ite_true]
  linarith only [a.diag_bound hi j j l,a.damp hf hij hil,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr a.c_le)]

theorem pay (hi : Fixed f i) (hf : Pure f) (hij : i ≠ j)
    (hb : ∀ l, move f j l ≤ b) (hkl : k ≠ l) :
    bond f k l + a.credit i j (diag f i j) b k l + a.credit i j (diag f i j) b l k ≤
      bond (a.turn i j f) k l := by
  by_cases hki : k=i
  · subst k
    by_cases hlj : l=j
    · subst l
      simp [credit,hij.symm,a.selected hi]
      linarith
    exact a.anchored hi hf (Ne.symm hlj) hkl b
  by_cases hkj : k=j
  · subst k
    by_cases hli : l=i
    · subst l
      rw [bond_sym f j i,bond_sym _ j i]
      simp [credit,hij.symm,a.selected hi]
      linarith
    exact a.incident hi hf hij (Ne.symm hli) hkl (hb _)
  rw [bond_sym f k l,bond_sym _ k l,add_right_comm]
  by_cases hli : l=i
  · subst l
    exact a.anchored hi hf (Ne.symm hkj) hkl.symm b
  by_cases hlj : l=j
  · subst l
    exact a.incident hi hf hij (Ne.symm hki) hkl.symm (hb _)
  simp [credit,hki,hkj,hli,hlj,bond,a.diag_away hi hli hlj hki hkj,
    a.move_away hi hli hlj hki hkj]

end Angle

end Ohmic.Fock.Hard
