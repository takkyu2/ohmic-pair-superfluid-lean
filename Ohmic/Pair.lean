module

public import Ohmic.Lattice

/-! On-site and separated charge blocks. Count all neutral returns and translations. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Net Laplace

variable {V : Type} [Fintype V] {J : V → V → ℝ} {z p t u : ℝ}

def onSite (i : V × V) := point i.1 i.2

omit [Fintype V] in
theorem pair_zero (i : V × V) : (pairNet J).r i = 0 ↔ i.1 = i.2 := by
  constructor
  · intro h
    by_contra he
    exact point_ne he (funext fun j => sub_eq_zero.mp (congrFun h j))
  · intro h
    ext j
    simp [pairNet,h]

omit [Fintype V] in
theorem pair_unique {i k : V × V} (h : i.1 ≠ i.2) (he : (pairNet J).r i = (pairNet J).r k) :
    i = k := by
  have h1 := congrFun he i.1
  have h2 := congrFun he i.2
  simp only [pairNet,point,ite_true,ite_eq_right h,ite_eq_right h.symm] at h1 h2
  apply Prod.ext
  · by_contra hx
    rw [ite_eq_right (Ne.symm hx)] at h1
    split at h1 <;> norm_num at h1
  · by_contra hx
    rw [ite_eq_right (Ne.symm hx)] at h2
    split at h2 <;> norm_num at h2

omit [Fintype V] in
theorem site_block : (pairNet J).BlockVector 0 onSite := by
  intro i hi
  rw [pair_zero]
  by_contra he
  simp [onSite,point,he] at hi

omit [Fintype V] in
theorem site_nn (i : V × V) : 0 ≤ onSite i := by
  unfold onSite point
  split <;> norm_num

theorem site_unit : scalarNorm (onSite (V := V)) = (Fintype.card V : ℝ) := by
  rw [scalarNorm,Fintype.sum_prod_type]
  simp [onSite,point,ite_pow]

theorem site_cost : (pairNet J).scalarCost onSite = (Fintype.card V : ℝ) := by
  simp [scalarCost,onSite,point,pairNet,Fintype.sum_prod_type,ite_pow,mul_ite]

omit [Fintype V] in
theorem other_site [Nontrivial V] (J : V → V → ℝ) : ∃ i, (pairNet J).D i = 0 := by
  obtain ⟨x,y,h⟩ := exists_pair_ne V
  exact ⟨(x,y),by simp [pairNet,point,h]⟩

omit [Fintype V] in
theorem max_site (J : V → V → ℝ) (i : V × V) : (pairNet J).D i ≤ 1 := by
  simp only [pairNet,point]
  split <;> norm_num

namespace Lattice

variable (h : Lattice J z)
include h

theorem next_site (i : V × V) : (pairNet J).next onSite i = 2 * J i.1 i.2 := by
  unfold Net.next
  rw [Fintype.sum_prod_type]
  have he (x : V) : (∑ y, (pairNet J).B i (x,y) * onSite (x,y)) =
      (pairNet J).B i (x,x) := by simp [onSite,point,mul_ite]
  simp only [he]
  simp only [pairNet,Finset.sum_add_distrib, Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [h.sym i.2 i.1,two_mul]

theorem next_cost : (pairNet J).scalarCost ((pairNet J).next onSite) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [h.next_site]
  simp only [pairNet,point]
  split
  · rename_i hi
    simp [hi,h.diag]
  · simp

theorem next_square : scalarNorm ((pairNet J).next onSite) =
    4*z * (Fintype.card V : ℝ) := by
  have he (i : V × V) : ((pairNet J).next onSite i)^2 = 4 * J i.1 i.2 := by
    rw [h.next_site]
    rcases h.bin i.1 i.2 with h|h <;> norm_num [h]
  simp only [scalarNorm,he,Fintype.sum_prod_type,← Finset.mul_sum,h.row,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem site_hop : (pairNet J).scalarHop onSite = 4*z * (Fintype.card V : ℝ) := by
  rw [site_block.square,h.next_square]

theorem count_pair (j : V × V) (hj : j.1 = j.2) : (pairNet J).count j = 4*z := by
  have h1 (i : V × V) : (∑ k, (pairNet J).neutral i j k) =
      (pairNet J).B i j * (pairNet J).next onSite i := by
    rw [Net.next,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : (pairNet J).block j k = onSite k := by
      simp only [block,(pair_zero j).mpr hj,eq_comm (a := (0:V → ℝ)),pair_zero,onSite,point]
    rw [neutral,he,mul_assoc]
  have h2 (i : V × V) : (pairNet J).B i j * (pairNet J).next onSite i =
      2 * (pairNet J).B j i := by
    rw [h.pair_sym j i,h.next_site]
    by_cases h0 : (pairNet J).B i j = 0
    · rw [h0];ring
    have he : J i.1 i.2 = 1 := by
      rcases h.bin i.1 i.2 with hz|hz
      · exfalso
        have hz' := (h.sym i.2 i.1).trans hz
        apply h0
        simp only [pairNet,← hj]
        split_ifs <;> grind
      · exact hz
    rw [he];ring
  simp only [count,h1,h2,← Finset.mul_sum,h.pair_row]
  ring

theorem count_split_pair (j : V × V) (hj : j.1 ≠ j.2) : (pairNet J).count j = 2*z :=
  count_isolated h.pair_regular h.pair_row h.pair_binary j (fun _ => pair_unique hj)

theorem pair_edge [Nontrivial V] (hu : 0 ≤ u) :
    (pairNet J).effectiveEdge u = min (u-4*z) (-(2*z)) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have he := effective_le h.pair_regular hu onSite
      rw [site_unit,effective,site_cost,h.site_hop] at he
      apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card V:ℝ) by positivity)
      linarith
    · obtain ⟨j,hj⟩ := other_site J
      simpa [hj] using point_upper h.pair_regular hu h.pair_row h.pair_binary j
  · apply eff_row h.pair_regular
    intro i
    by_cases hi : i.1 = i.2
    · rw [h.count_pair i hi]
      simp [pairNet,point,hi]
    · rw [h.count_split_pair i hi]
      simp [pairNet,point,hi]

end Lattice

end Fock
end Ohmic
