module

public import Ohmic.HardBlocks
public import Ohmic.Lattice

/-! Linear two-step bounds, retaining the contact term. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {z u : ℝ} {R : V → V → ℝ}

theorem second_one (x : Basis V n) (s : Bool) (i j : V) :
    second x s i j (fun _ => 1) = 1 + (if live x (!s) i j then 1 else 0) := rfl

theorem one_bound (hg : Graph J) (x : Basis V n) (s : Bool) (i j : V) :
    factor J x s i j * second x s i j (fun _ => 1) ≤
      (N x s i + N x true i * N x false i) * J i j := by
  have hj := graph_nn hg i j
  rw [second_one]
  by_cases h : live x s i j
  · have he : N x s i = 1 := by simp [N,h.1]
    by_cases h' : live x (!s) i j
    · have hf : N x (!s) i = 1 := by simp [N,h'.1]
      have hc : N x true i * N x false i = 1 := by
        cases s <;> simp only [Bool.not_false,Bool.not_true] at hf <;> rw [he,hf,one_mul]
      simp [factor,h,h',hc,he,mul_comm]
    have hn := mul_nonneg (N_mem x true i).1 (N_mem x false i).1
    simp only [factor,ite_eq_left h,ite_eq_right h',he]
    nlinarith [mul_nonneg hn hj]
  have := (N_mem x true i).1
  have := (N_mem x false i).1
  have := (N_mem x s i).1
  rw [factor,ite_eq_right h,zero_mul]
  positivity

theorem count_bound (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ z) (x : Basis V n) :
    (model J n).count x ≤ (pop n + 2*pairs x)*z := by
  have h (s : Bool) : (∑ i, ∑ j, factor J x s i j * second x s i j (fun _ => 1)) ≤
      ((n s:ℝ) + pairs x)*z := by
    rw [← count x s,pairs,← Finset.sum_add_distrib,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_le_sum fun j _ => one_bound hg x s i j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hz i)
      (add_nonneg (N_mem x s i).1 (mul_nonneg (N_mem x true i).1 (N_mem x false i).1))
  have he := neutral_row hg x (fun _ => 1)
  simp only [mul_one,Fintype.sum_bool] at he
  rw [Net.count,he,pop]
  linarith only [h true,h false]

theorem rows_bound (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ z) (f : Basis V n → ℝ) :
    (model J n).scalarHop f ≤
      z * (pop n * scalarNorm f + 2*(model J n).scalarCost f) := by
  refine (scalar_rows (graph_reg hg n) f).trans ?_
  simp only [scalarNorm,scalarCost,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  change _ ≤ z * (pop n * f x ^ 2 + 2 * (pairs x * f x ^ 2))
  linarith only [mul_le_mul_of_nonneg_right (count_bound hg hz x) (sq_nonneg (f x))]

theorem double_pairs (x : Basis V n) : 2 * pairs x ≤ pop n := by
  have hf : pairs x ≤ n false := by
    rw [← count x false]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (N_mem x false i).1 (N_mem x true i).2
  rw [pop,two_mul]
  exact add_le_add (pair_bounds x).2 hf

theorem hop_particles (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ 4) (f : Basis V n → ℝ) :
    (model J n).scalarHop f ≤ 8*pop n*scalarNorm f := by
  refine (scalar_rows (graph_reg hg n) f).trans ?_
  rw [scalarNorm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right ((count_bound hg hz x).trans ?_) (sq_nonneg _)
  linarith only [double_pairs x]

theorem hop_vol (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ 4) (f : Basis V n → ℝ) :
    (model J n).scalarHop f ≤ 16*Fintype.card V*scalarNorm f := by
  refine (scalar_rows (graph_reg hg n) f).trans ?_
  rw [scalarNorm,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right ((count_bound hg hz x).trans ?_) (sq_nonneg _)
  unfold pop
  linarith only [(pair_bounds x).2,size_bound x true,size_bound x false]

theorem hop_order (hg : Graph J) (hr : Graph R) (h : ∀ i j, R i j ≤ J i j)
    {f : Basis V n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (model R n).scalarHop f ≤ (model J n).scalarHop f := by
  rw [form_expansion hg,form_expansion hr]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ?_) (hf x)
  · unfold factor
    split <;> first | exact h _ _ | exact le_rfl
  unfold second
  split <;> exact add_nonneg (hf x) (by first | exact hf _ | exact le_rfl)

end Ohmic.Fock.Hard
