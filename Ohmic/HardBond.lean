module

public import Ohmic.HardQuarter

/-! Oriented bond expectations and complementary-bit exchange. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {i j k l : V} {x : Basis V n} {f : Basis V n → ℝ}

def different (x : Basis V n) (i j : V) : ℝ :=
  if x.val true i = x.val true j then 0 else 1

def diag (f : Basis V n → ℝ) (i j : V) :=
  ∑ x, different x i j * f x^2

def move (f : Basis V n → ℝ) (i j : V) :=
  ∑ x, different x i j * (f x * f (both x i j))

def bond (f : Basis V n → ℝ) (i j : V) := diag f i j + move f i j

def score (J : V → V → ℝ) (f : Basis V n → ℝ) := ∑ i, ∑ j, J i j * bond f i j

def Fixed (f : Basis V n → ℝ) (i : V) :=
  ∀ x y, f x ≠ 0 → f y ≠ 0 → x.val true i = y.val true i

theorem diff_range (x : Basis V n) (i j : V) :
    0 ≤ different x i j ∧ different x i j ≤ 1 := by
  unfold different
  split <;> norm_num

theorem diff_sym (x : Basis V n) (i j : V) : different x i j = different x j i := by
  unfold different
  simp only [eq_comm (a:=x.val true i) (b:=x.val true j)]

theorem diff_both (x : Basis V n) (i j : V) :
    different (both x i j) i j = different x i j := by
  rw [diff_sym x i j]
  simp [different,both_val]

theorem diag_sym (f : Basis V n → ℝ) (i j : V) : diag f i j = diag f j i := by
  simp only [diag,diff_sym _ i j]

theorem move_sym (f : Basis V n → ℝ) (i j : V) : move f i j = move f j i := by
  simp only [move,diff_sym _ i j,both_sym _ i j]

theorem bond_sym (f : Basis V n → ℝ) (i j : V) : bond f i j = bond f j i :=
  congrArg₂ (· + ·) (diag_sym f i j) (move_sym f i j)

theorem diag_nn (f : Basis V n → ℝ) (i j : V) : 0 ≤ diag f i j :=
  Finset.sum_nonneg fun x _ => mul_nonneg (diff_range x i j).1 (sq_nonneg _)

theorem move_nn (hf : ∀ x, 0 ≤ f x) (i j : V) : 0 ≤ move f i j :=
  Finset.sum_nonneg fun x _ => mul_nonneg (diff_range x i j).1 (mul_nonneg (hf _) (hf _))

theorem move_le (f : Basis V n → ℝ) (i j : V) : move f i j ≤ scalarNorm f := by
  have h : 2*move f i j ≤ ∑ x, (f x^2 + f (both x i j)^2) := by
    rw [move,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold different
    split
    · nlinarith [sq_nonneg (f x),sq_nonneg (f (both x i j))]
    nlinarith [sq_nonneg (f x - f (both x i j))]
  rw [Finset.sum_add_distrib,reindex (fun x => f x ^ 2)] at h
  unfold scalarNorm
  linarith

theorem Fixed.no_cross (h : Fixed f i) (x : Basis V n) (j : V) :
    different x i j * (f x * f (both x i j)) = 0 := by
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : f (both x i j) = 0
  · simp [hy]
  have he := h x _ hx hy
  rw [both_val,Equiv.swap_apply_left] at he
  simp [different,he]

theorem Fixed.no_move (h : Fixed f i) (j : V) : move f i j = 0 :=
  Finset.sum_eq_zero (fun x _ => h.no_cross x j)

theorem diff_else (x : Basis V n) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    different (both x i j) k l = different x k l := by
  simp [different,both_val,Equiv.swap_apply_of_ne_of_ne hki hkj,
    Equiv.swap_apply_of_ne_of_ne hli hlj]

theorem moves_commute (x : Basis V n) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) :
    both (both x i j) k l = both (both x k l) i j := by
  apply Subtype.ext
  funext s a
  simp only [both_val]
  have aux : Equiv.swap i j (Equiv.swap k l a) = Equiv.swap k l (Equiv.swap i j a) := by
    by_cases h : a = i
    · subst a; simp [Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm,
        Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm]
    by_cases h' : a = j
    · subst a; simp [Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm,
        Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm]
    by_cases t : a = k
    · subst a; simp [Equiv.swap_apply_of_ne_of_ne hki hkj,Equiv.swap_apply_of_ne_of_ne hli hlj]
    by_cases t' : a = l
    · subst a; simp [Equiv.swap_apply_of_ne_of_ne hki hkj,Equiv.swap_apply_of_ne_of_ne hli hlj]
    simp [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne t t']
  rw [aux]

end Ohmic.Fock.Hard
