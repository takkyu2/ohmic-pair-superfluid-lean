module

public import Ohmic.SliceLower
public import Ohmic.Positive
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Rev

/-! Cutting a time-ordered product into two half words with opposite orientations. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

variable {X V S : Type} {k n : ℕ}

abbrev Word (X : Type) (k : ℕ) := Fin k → X

def left (i : Fin k) : Fin (k+k) := i.castAdd k
def right (i : Fin k) : Fin (k+k) := Fin.natAdd k i.rev

def join (x y : Word X k) : Word X (k+k) := Fin.append x (y ∘ Fin.rev)

@[simp] theorem join_left (x y : Word X k) (i : Fin k) : join x y (left i) = x i :=
  Fin.append_left ..

@[simp] theorem join_right (x y : Word X k) (i : Fin k) : join x y (right i) = y i := by
  rw [join,right,Fin.append_right,Function.comp_apply,Fin.rev_rev]

def halves : Word X k × Word X k ≃ Word X (k+k) where
  toFun p := join p.1 p.2
  invFun z := (z ∘ left, z ∘ right)
  left_inv p := by ext <;> simp
  right_inv z := by
    change Fin.append (z ∘ left) ((z ∘ right) ∘ Fin.rev) = z
    have hr : (z ∘ right) ∘ Fin.rev = fun i => z (Fin.natAdd k i) := by
      funext i
      simp [right]
    rw [hr]
    exact Fin.append_castAdd_natAdd

theorem paired {R : Type} [AddCommMonoid R] (f : Fin (k+k) → R) :
    ∑ i, f i = (∑ i, f (left i)) + ∑ i, f (right i) := by
  rw [Fin.sum_univ_add]
  exact congrArg (_ + ·) (Equiv.sum_comp (Fin.revPerm (n:=k)) (fun i => f (Fin.natAdd k i))).symm

theorem paired_square (f : Fin (k+k) → Fin (k+k) → ℝ) (h : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, ∑ j, f (left i) (left j)) +
      (∑ i, ∑ j, f (right i) (right j)) + 2 * ∑ i, ∑ j, f (left i) (right j) := by
  have ht : ∑ i, ∑ j, f (right i) (left j) = ∑ i, ∑ j, f (left i) (right j) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h _ _
  rw [paired]
  simp only [paired (k:=k),sum_add_distrib,ht]
  ring

def gap (i j : Fin k) := |(i.val:ℝ) - j.val|

theorem gap_symm (i j : Fin k) : gap i j = gap j i := abs_sub_comm ..

@[simp] theorem gap_left (i j : Fin k) : gap (left i) (left j) = gap i j := rfl

@[simp] theorem gap_right (i j : Fin k) : gap (right i) (right j) = gap i j := by
  have e (a : Fin k) : ((right a).val:ℝ) = 2*(k:ℝ) - 1 - a.val := by
    simp only [right,Fin.val_natAdd,Fin.val_rev]
    rw [Nat.cast_add,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [gap,e,e,show 2*(k:ℝ) - 1 - i.val - (2*(k:ℝ) - 1 - j.val) = (j.val:ℝ) - (i.val:ℝ) by ring,
    abs_sub_comm]
  rfl

theorem gap_cross (i j : Fin k) : gap (left i) (right j) = 2*(k:ℝ) - 1 - i.val - j.val := by
  have e : (left i).val ≤ (right j).val := by
    simp only [right,left,Fin.val_castAdd,Fin.val_natAdd]
    omega
  rw [gap,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast e))]
  simp only [left,right,Fin.val_castAdd,Fin.val_natAdd,Fin.val_rev]
  rw [Nat.cast_add,Nat.cast_sub (by omega)]
  push_cast
  ring

end Ohmic.Mirror
