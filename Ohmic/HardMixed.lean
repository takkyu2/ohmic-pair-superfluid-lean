module

public import Ohmic.HardPush

/-! Two-step hopping as a sum over directed edges, with both possible time orderings. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {i j : V} {x : Basis V n} {f : Basis V n → ℝ}

def mobile (x : Basis V n) (i j : V) :=
  (live x true i j ∧ live x false i j) ∨ (live x true j i ∧ live x false j i)

def costDiff (x : Basis V n) (i j : V) :=
  totalAt x i + totalAt x j - totalAt x i * totalAt x j - spin x i * spin x j

def oldDiag (f : Basis V n → ℝ) (i j : V) := ∑ x, costDiff x i j * f x^2

def oldMove (f : Basis V n → ℝ) (i j : V) :=
  ∑ x, if mobile x i j then f x * f (both x i j) else 0

def oriented (J : V → V → ℝ) (f : Basis V n → ℝ) (i j : V) :=
  ∑ x, ∑ s, f x * (factor J x s i j * second x s i j f)

theorem hop_oriented (hg : Graph J) (f : Basis V n → ℝ) :
    (model J n).scalarHop f = ∑ i, ∑ j, oriented J f i j := by
  rw [form_expansion hg]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold oriented
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s:=Finset.univ (α:=V)) (t:=Finset.univ (α:=Basis V n))]
  conv_rhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Basis V n)) (t:=Finset.univ (α:=Bool))]

theorem oriented_both (hg : Graph J) (f : Basis V n → ℝ) (i j : V) :
    oriented J f i j + oriented J f j i =
      J i j * (oldDiag f i j + 2 * oldMove f i j) := by
  simp only [oriented,oldDiag,oldMove,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool,factor,second,Bool.not_false,Bool.not_true,hg.sym j i,
    both_sym x j i,costDiff,totalAt,spin,N,mobile,live]
  rcases Bool.eq_false_or_eq_true (x.val true i) with a|a <;>
    rcases Bool.eq_false_or_eq_true (x.val false i) with b|b <;>
    rcases Bool.eq_false_or_eq_true (x.val true j) with c|c <;>
    rcases Bool.eq_false_or_eq_true (x.val false j) with d|d <;>
    simp [a,b,c,d] <;> ring_nf
  simp

theorem expanded (hg : Graph J) (f : Basis V n → ℝ) :
    2*(model J n).scalarHop f = weightedEdges J (fun i j => oldDiag f i j + 2*oldMove f i j) := by
  have he : (∑ j, ∑ i, oriented J f i j) = ∑ i, ∑ j, oriented J f i j := Finset.sum_comm
  rw [hop_oriented hg,two_mul,← he]
  conv_lhs => lhs; rw [he]
  simp only [weightedEdges,← Finset.sum_add_distrib,oriented_both hg]

theorem pure_diagonal (h : Paired x) (i j : V) :
    costDiff x i j = 2*different x i j := by
  simp only [costDiff,totalAt,spin,N,h.same false,different]
  cases x.val true i <;> cases x.val true j <;> norm_num

theorem pure_mobile (h : Paired x) (i j : V) :
    mobile x i j ↔ x.val true i ≠ x.val true j := by
  simp only [mobile,live,h.same false]
  cases x.val true i <;> cases x.val true j <;> simp

theorem pure_bond (hf : Pure f) (i j : V) :
    oldDiag f i j + 2*oldMove f i j = 2*bond f i j := by
  simp only [oldDiag,oldMove,bond,diag,move,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  have h := hf.2 x hx
  by_cases ht : x.val true i = x.val true j <;>
    simp [pure_diagonal h,pure_mobile h,different,ht]
  ring

theorem pure_score (hg : Graph J) (hf : Pure f) :
    (model J n).scalarHop f = score J f := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [expanded hg]
  simp only [pure_bond hf,weightedEdges,score,Finset.mul_sum,mul_left_comm _ (2:ℝ)]

end Ohmic.Fock.Hard
