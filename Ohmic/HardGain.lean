module

public import Ohmic.HardDamp

/-! A quantitative local energy improvement for degree four. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {i j : V} {f : Basis V n → ℝ} {b : ℝ}

def weightedEdges (J B : V → V → ℝ) := ∑ i, ∑ j, J i j * B i j

theorem edges_flip (hg : Graph J) (B : V → V → ℝ) :
    weightedEdges J (fun i j => B j i) = weightedEdges J B := by
  unfold weightedEdges
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg.sym j i]

theorem special_sum (h : Lattice J 4) (he : J i j = 1) (x y : ℝ) :
    (∑ l, J i l * (if l = j then x else y)) = x + 3*y := by
  have hh (l) : (if l = j then x else y) = (if l = j then x-y else 0) + y := by
    split <;> ring
  simp only [hh,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h.row,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,he]
  ring

namespace Angle
variable (a : Angle)

def gain (a : Angle) := 4*a.c*a.v-12*a.v^2

def lost (a : Angle) := 6*(1-a.c)

theorem total (h : Lattice J 4) (he : J i j = 1) (D b : ℝ) :
    2 * weightedEdges J (a.credit i j D b) = a.gain*D - a.lost*b := by
  have hij : i ≠ j := by rintro rfl; simp [h.diag] at he
  have hx (k l) : a.credit i j D b k l =
      (if k=i then (if l=j then a.c*a.v*D else -(a.v^2*D)) else 0) +
      (if k=j then (if l=i then a.c*a.v*D else -(a.v^2*D)-(1-a.c)*b) else 0) := by
    by_cases hk : k=i
    · subst k; simp [credit,hij]
    simp [credit,hk]
  have hr : J j i = 1 := (h.sym j i).trans he
  unfold weightedEdges
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [hx,mul_add,Finset.sum_add_distrib]
  have hm (x y : ℝ) (P : Prop) [Decidable P] : x * (if P then y else 0) =
      if P then x*y else 0 := by split <;> simp
  simp only [hm,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [special_sum h he,special_sum h hr]
  unfold gain lost
  ring

theorem improve (h : Lattice J 4) (he : J i j = 1) (hf : Pure f) (hi : Fixed f i)
    (hb : ∀ l, move f j l ≤ b) :
    score J f + (a.gain*diag f i j - a.lost*b) ≤ score J (a.turn i j f) := by
  have hg : Graph J := ⟨h.bin,h.sym,h.diag⟩
  have hij : i ≠ j := by rintro rfl; simp [h.diag] at he
  let w := a.credit i j (diag f i j) b
  have hh : score J f + weightedEdges J w + weightedEdges J (fun k l => w l k) ≤
      score J (a.turn i j f) := by
    simp only [score,weightedEdges,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hkl : k=l
    · subst k; simp [h.diag]
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (a.pay hi hf hij hb hkl) (graph_nn hg k l)
  rw [edges_flip hg w] at hh
  rw [← a.total h he]
  unfold w at hh
  linarith

end Angle

end Ohmic.Fock.Hard
