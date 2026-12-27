module

public import Ohmic.ModeCompact

/-! A normalized nonnegative eigenvector at the bottom of the second-order matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {V C : Type} [Fintype V] [Fintype C] {T : Net V C} {K u : ℝ}

def firstMode (T : Net V C) (u : ℝ) : Prop :=
  (∀ b, T.effectiveEdge u * scalarNorm b ≤ T.effective u b) ∧
  ∃ a : C → ℝ, (∀ j, 0 ≤ a j) ∧ scalarNorm a = 1 ∧ T.effective u a = T.effectiveEdge u ∧
    ∀ j, (∑ k, ((if j = k then u*T.D j else 0) - ∑ i, T.neutral i j k) * a k) =
      T.effectiveEdge u * a j

theorem positive_trial [Nonempty C] (hr : T.Regular K) (hu : 0 ≤ u) :
    ∃ a : C → ℝ, (∀ i, 0 ≤ a i) ∧ scalarNorm a = 1 ∧ T.effective u a = T.effectiveEdge u := by
  obtain ⟨f,hf,he⟩ := attained hr hu
  let a := fun i => |f i|
  have ha : scalarNorm a = 1 := by simpa only [scalarNorm,a,sq_abs] using! hf
  have hc : T.scalarCost a = T.scalarCost f := by simp only [scalarCost,a,sq_abs]
  have hh : T.scalarHop f ≤ T.scalarHop a := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left ?_ (hr.neutral_nn i j k)
    exact (le_abs_self (f j * f k)).trans_eq (abs_mul ..)
  refine ⟨a,fun _ => abs_nonneg _,ha,le_antisymm ?_ (by simpa [ha] using effective_le hr hu a)⟩
  rw [← he,effective,effective,hc]
  exact sub_le_sub_left hh _

omit [Fintype V] in
theorem br_row (L : Ker C) (v : Vec C) (i : C) :
    br L (ket i) v = ∑ j, L i j * v j := by
  rw [br,lin_atom,lin_sum]
  rw [← Finset.sum_subset (Finset.subset_univ v.support) (f:=fun j => L i j * v j) (by
    intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj])]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem first_mode [Nonempty C] (hr : T.Regular K) (hu : 0 ≤ u) : firstMode T u := by
  obtain ⟨a,ha,hn,he⟩ := positive_trial hr hu
  refine ⟨effective_le hr hu,a,ha,hn,he,fun j => ?_⟩
  let v : Vec C := Finsupp.equivFunOnFinite.symm a
  have hv : (fun i => v i) = a := by simp [v]
  have h := (sharp_scalar hr hu).bound.cs (ket j) v
  rw [br_minus _ _ v v,br_mul,br_scalar,br_point,hv,he,hn,mul_one,sub_self,mul_zero] at h
  have h₀ := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  rw [br_minus,br_mul,br_row,br_row point] at h₀
  have hv' (i : C) : v i = a i := congrFun hv i
  simp only [hv',point,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h₀
  exact sub_eq_zero.mp h₀

end Ohmic.Fock.Friedrichs
