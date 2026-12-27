module

public import Ohmic.Lower

/-! Lifting real effective energies to arbitrary states of the residual bath. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

def effectiveSet (T : Net V C) (u : ℝ) : Set ℝ :=
  {e | ∃ a : C → ℝ, 0 < scalarNorm a ∧ T.effective u a / scalarNorm a = e}

def effectiveEdge (T : Net V C) (u : ℝ) := sInf (T.effectiveSet u)

theorem A_pos {t : ℝ} (hp : 1 < p) (ht : 0 < t) : 0 < A p t :=
  div_pos (pow_pos ht _) (by linarith)

theorem A_nn (hp : 1 < p) (t : ℝ) : 0 ≤ A p t :=
  div_nonneg (sq_nonneg _) (by linarith)

omit [Fintype V] in
theorem scalarNorm_nn (a : C → ℝ) : 0 ≤ scalarNorm a := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
theorem scalarNorm_pos {a : C → ℝ} {i : C} (hi : a i ≠ 0) : 0 < scalarNorm a :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem scalar_rows (h : T.Regular K) (a : C → ℝ) :
    T.scalarHop a ≤ ∑ j, T.count j * a j ^ 2 := by
  unfold scalarHop count
  rw [← totals T.neutral (fun j => a j ^ 2)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← symmetric_sum _ (neutral_sym (T := T) i) (fun j => a j ^ 2)]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a j - a k)]) (h.neutral_nn ..)

theorem scalar_le (h : T.Regular K) (a : C → ℝ) :
    T.scalarHop a ≤ K^2 * scalarNorm a := by
  refine (scalar_rows h a).trans ?_
  rw [scalarNorm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.count_le j) (sq_nonneg _)

theorem scalar_nonneg (h : T.Regular K) (a : C → ℝ) : 0 ≤ T.scalarCost a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (h.cost j) (sq_nonneg _)

theorem effective_bdd (h : T.Regular K) {u : ℝ} (hu : 0 ≤ u) :
    BddBelow (T.effectiveSet u) := by
  refine ⟨-(K^2),?_⟩
  rintro _ ⟨a,ha,rfl⟩
  rw [le_div_iff₀ ha,effective]
  linarith [scalar_le h a,mul_nonneg hu (scalar_nonneg h a)]

theorem effective_le (h : T.Regular K) {u : ℝ} (hu : 0 ≤ u) (a : C → ℝ) :
    T.effectiveEdge u * scalarNorm a ≤ T.effective u a := by
  by_cases ha : 0 < scalarNorm a
  · apply (le_div_iff₀ ha).mp
    exact csInf_le (effective_bdd h hu) ⟨a,ha,rfl⟩
  have he : ∀ i, a i = 0 := fun i => by
    by_contra hn
    exact ha (scalarNorm_pos hn)
  simp [effective,scalarNorm,scalarCost,scalarHop,he]

theorem effective_nonpos (h : T.Regular K) {u : ℝ} (hu : 0 ≤ u)
    (hz : ∃ j, T.D j = 0) : T.effectiveEdge u ≤ 0 := by
  obtain ⟨j,hj⟩ := hz
  let e := fun i => if i = j then (1:ℝ) else 0
  have he : scalarNorm e = 1 := by simp [scalarNorm,e,ite_pow]
  have hd : T.scalarCost e = 0 := by simp [scalarCost,e,ite_pow,mul_ite,hj]
  have hc : 0 ≤ T.scalarHop e := by
    have hn (i) : 0 ≤ e i := by unfold e; split <;> norm_num
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => Finset.sum_nonneg
      fun k _ => mul_nonneg (h.neutral_nn i l k) (mul_nonneg (hn l) (hn k))
  have hh := effective_le h hu e
  rw [he,effective,hd] at hh
  linarith

variable [MeasurableSpace V]

theorem lift_scalar (v : C → Packet V p) {e u : ℝ}
    (h : ∀ a, e * scalarNorm a ≤ T.effective u a) :
    e * size v ≤ u * T.penalty v - T.back v := by
  obtain ⟨a,ha⟩ := decompose (psd_inner _) v
  have hs : size v = ∑ l, scalarNorm (a l) := by
    simp only [size,ha,scalarNorm,sq]
    rw [Finset.sum_comm]
  have hd : T.penalty v = ∑ l, T.scalarCost (a l) := by
    simp only [penalty,ha,scalarCost,sq,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hb : T.back v = ∑ l, T.scalarHop (a l) := by
    simp only [back,ha,scalarHop,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [hs,hd,hb,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun l _ => h (a l)

end Net

end Fock
end Ohmic
