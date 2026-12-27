module

public import Ohmic.HardFactor

/-! Cutting the microscopic and effective Hamiltonians at the same conserved occupations. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

/-- Use the same finite enumeration after a site restriction. -/
scoped instance (priority := high) basisFinite (V : Type) [Fintype V] (n : Bool → ℕ) :
    Fintype (Basis V n) := inferInstance

variable {S : Set V} {k : Counts} {p t u U : ℝ}

theorem graph_reg (hg : Graph J) (n : Bool → ℕ) :
    (model J n).Regular (((n true:ℝ)+n false)*(Fintype.card V:ℝ)) := by
  apply regular hg _ le_rfl
  intro i
  have hh (j) (_ : j ∈ Finset.univ) : J i j ≤ 1 := by
    rcases hg.bin i j with h|h <;> simp [h]
  simpa using Finset.sum_le_sum hh

theorem point_cut (x y : Fiber S n k) :
    point x.val y.val = point (left S x) (left S y) * point (right S x) (right S y) := by
  simp only [point,basis_eq S,ite_and]
  split <;> simp

def effectiveSum (J : V → V → ℝ) (S : Set V) (u : ℝ) (k : Counts) :=
  (model (sub S J) k.1).effectiveEdge u + (model (sub Sᶜ J) k.2).effectiveEdge u

theorem effective_cut (hg : Graph J) (hs : SplitAt S J) (x y : Fiber S n k) (u : ℝ) :
    (model J n).scalarK u x.val y.val =
    joint point ((model (sub S J) k.1).scalarK u)
      point ((model (sub Sᶜ J) k.2).scalarK u) (separate S x) (separate S y) := by
  simp only [joint,separate,scalarKernel_eq hg,scalarKernel_eq (graph_sub hg S),
    scalarKernel_eq (graph_sub hg Sᶜ),pairKernel_cut hs,pairs_split S x]
  by_cases hl : left S x = left S y <;> by_cases hr : right S x = right S y <;>
    simp [point,basis_eq S,hl,hr]; ring

theorem effective_min [Nonempty (Basis V n)] (hg : Graph J) (hs : SplitAt S J) (hu : 0 ≤ u) :
    Least (marks S n) (effectiveSum J S u) ((model J n).effectiveEdge u) := by
  apply (sharp_scalar (graph_reg hg n) hu).sectors _ (mark S) (mark_mem S)
  · intro x y h
    have h' : x ≠ y := fun he => h (congrArg _ he)
    refine ⟨by simp [point,h'],?_⟩
    rw [scalarK]
    have hz : ∑ i, (model J n).neutral i x y = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hx : hopping J i x = 0
      · simp [neutral,model,hx]
      have hy : hopping J i y = 0 := by
        by_contra hy; exact h ((preserves hs hx).symm.trans (preserves hs hy))
      simp [neutral,model,hy]
    simp [hz,h']
  intro k hk
  obtain ⟨x⟩ := marked S hk
  let : Nonempty (Basis S k.1) := ⟨left S x⟩
  let : Nonempty (Basis (Sᶜ : Set V) k.2) := ⟨right S x⟩
  have h := (sharp_scalar (graph_reg (graph_sub hg S) k.1) hu).prod
    (sharp_scalar (graph_reg (graph_sub hg Sᶜ) k.2) hu)
  unfold effectiveSum
  apply h.via (separate S) (joined S k hk)
  · exact fun i j => point_cut i j
  · exact fun i j => effective_cut hg hs i j u

end Ohmic.Fock.Hard
