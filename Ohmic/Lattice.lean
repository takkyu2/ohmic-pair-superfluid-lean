module

public import Ohmic.Integer

/-! One particle and a distinguishable pair on a simple regular lattice. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Net Laplace

variable {V : Type} [Fintype V] {J : V → V → ℝ} {z p t u : ℝ}

structure Lattice (J : V → V → ℝ) (z : ℝ) : Prop where
  bin : ∀ i j, J i j = 0 ∨ J i j = 1
  diag : ∀ i, J i i = 0
  sym : ∀ i j, J i j = J j i
  row : ∀ i, ∑ j, J i j = z

def oneNet (J : V → V → ℝ) : Net V V := ⟨point,J,fun _ => 0⟩

def pairNet (J : V → V → ℝ) : Net V (V × V) where
  r i := fun j => point i.1 j - point i.2 j
  B i k := (if i.2 = k.2 then J i.1 k.1 else 0) +
    (if i.1 = k.1 then J i.2 k.2 else 0)
  D i := point i.1 i.2

namespace Lattice

variable (h : Lattice J z)

include h

theorem nn (i j : V) : 0 ≤ J i j := by
  rcases h.bin i j with he|he <;> simp [he]

theorem degree_nn [Nonempty V] : 0 ≤ z := by
  obtain ⟨i⟩ := ‹Nonempty V›
  rw [← h.row i]
  exact Finset.sum_nonneg fun j _ => h.nn i j

theorem single_regular : (oneNet J).Regular z := by
  refine ⟨h.nn,h.sym,fun i => (h.row i).le, ?_,fun _ => le_rfl⟩
  intro i j hij
  apply point_link
  exact fun he => hij (he.symm ▸ h.diag i)

theorem single_compatible : (oneNet J).Compatible 1 := by
  intro i j k hj hk he
  have hs := h.single_regular
  have ht := polarization ((oneNet J).r i) ((oneNet J).r j) ((oneNet J).r k)
  have h0 : j ≠ k := fun h => he (congrArg _ h)
  rw [hs.edge i j hj,hs.edge i k hk, show link ((oneNet J).r j)
      ((oneNet J).r k) ((oneNet J).r k) = 2 from point_link h0] at ht
  constructor <;> linarith

theorem single_count (i : V) : (oneNet J).count i = z :=
  count_isolated h.single_regular h.row h.bin i (fun _ he => by
    by_contra hn
    exact point_ne hn he)

theorem single_other (i : V) : (oneNet J).other i = z*(z-1) := by
  have hh := count_split h.single_regular h.row i
  rw [h.single_count] at hh
  linarith

theorem single_edge [Nonempty V] (hu : 0 ≤ u) : (oneNet J).effectiveEdge u = -z := by
  obtain ⟨i⟩ := ‹Nonempty V›
  apply le_antisymm
  · simpa [oneNet] using point_upper h.single_regular hu h.row h.bin i
  exact eff_row h.single_regular fun j => by rw [h.single_count]; simp [oneNet]

theorem pair_binary (i k : V × V) : (pairNet J).B i k = 0 ∨ (pairNet J).B i k = 1 := by
  simp only [pairNet]
  split_ifs
  · rename_i ha hb; simp [ha,hb,h.diag]
  · simpa using h.bin i.1 k.1
  · simpa using h.bin i.2 k.2
  · simp

theorem pair_row (i : V × V) : ∑ k, (pairNet J).B i k = 2*z := by
  simp only [pairNet,Finset.sum_add_distrib,Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp [h.row,two_mul]

theorem pair_sym (i k : V × V) : (pairNet J).B i k = (pairNet J).B k i := by
  simp only [pairNet]
  rw [h.sym i.1 k.1,h.sym i.2 k.2,eq_comm (a := i.1),eq_comm (a := i.2)]

theorem pair_regular : (pairNet J).Regular (2*z) := by
  refine ⟨fun i k => ?_,h.pair_sym,fun i => (h.pair_row i).le,?_,fun i => ?_⟩
  · rcases h.pair_binary i k with e|e <;> simp [e]
  · intro i k he
    by_cases h1 : i.1 = k.1
    · have h2 : i.2 ≠ k.2 := by
        intro h2
        exact he (by simp [pairNet,h1,h2,h.diag])
      simp only [pairNet,link,h1]
      rw [← point_link h2]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · have h2 : i.2 = k.2 := by
        by_contra h2
        exact he (by simp [pairNet,h1,h2])
      simp only [pairNet,link,h2,sub_sub_sub_cancel_right]
      exact point_link h1
  · simp only [pairNet,point]
    split <;> norm_num

theorem pair_compatible : (pairNet J).Compatible 2 := by
  apply integral_compatible h.pair_regular
  intro i j
  refine ⟨(if i.1 = j then 1 else 0) - (if i.2 = j then 1 else 0), ?_⟩
  simp only [pairNet,point]
  split_ifs <;> norm_num

end Lattice

end Fock
end Ohmic
