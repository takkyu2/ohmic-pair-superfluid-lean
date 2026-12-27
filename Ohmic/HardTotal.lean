module

public import Ohmic.HardBonus

/-! Sum the trial energy and the gain independently, retaining their different sign bounds. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ} {y : Basis V (equal k)} {f : Basis V (equal k) → ℝ} {r : V → ℝ}

theorem edge_add (J a b : V → V → ℝ) :
    weightedEdges J (fun i j => a i j + b i j) = weightedEdges J a + weightedEdges J b := by
  simp only [weightedEdges,mul_add,Finset.sum_add_distrib]

theorem edge_sub (J a b : V → V → ℝ) :
    weightedEdges J (fun i j => a i j - b i j) = weightedEdges J a - weightedEdges J b := by
  simp only [weightedEdges,mul_sub,Finset.sum_sub_distrib]

theorem edge_mul (J a : V → V → ℝ) (z : ℝ) :
    weightedEdges J (fun i j => a i j * z) = weightedEdges J a * z := by
  simp only [weightedEdges,mul_assoc,Finset.sum_mul]

theorem edge_diag (h : Lattice J 4) (b : V → ℝ) :
    weightedEdges J (fun i _ => b i) = 4*∑ i, b i := by
  unfold weightedEdges
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul,h.row]

theorem gradient_sum (h : Lattice J 4) (b : V → ℝ) :
    weightedEdges J (fun i j => b i ^ 2 + b j ^ 2 - 2*b i*b j) =
      8*(∑ i, b i^2) - 2*quadratic J b := by
  have hg : Graph J := ⟨h.bin,h.sym,h.diag⟩
  have hx : weightedEdges J (fun i j => 2*b i*b j) = 2*quadratic J b := by
    rw [quadratic,dot_field]
    simp only [weightedEdges,Finset.mul_sum,mul_assoc,mul_left_comm (J _ _) (2:ℝ)]
  rw [edge_sub,edge_add,hx,edges_flip hg (fun i _ => b i ^ 2),edge_diag h]
  ring

namespace Recolor

variable (h : Recolor r y f)
include h

theorem score_sum (hg : Graph J) (hq : quadratic J (spin y) ≤ quadratic J r) :
    2*(model J (equal k)).scalarHop f ≤ score J (push y true f)+score J (push y false f) := by
  have hh :
      weightedEdges J (fun i j => oldDiag f i j + 2*oldMove f i j +
          (r i*r j-spin y i*spin y j)*scalarNorm f) ≤
      weightedEdges J (fun i j => bond (push y true f) i j + bond (push y false f) i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.bond_sum i j) (graph_nn hg i j)
  rw [edge_add,edge_add J (bond (push y true f)),edge_mul,edge_sub,
    ← dot_field,← dot_field,← expanded hg] at hh
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq) (scalarNorm_nn f))) hh

theorem gain_sum (hg : Lattice J 4) (hq : quadratic J (spin y) ≤ 0) :
    16*threshold*((k:ℝ)*scalarNorm f-(model J (equal k)).scalarCost f) ≤
      weightedEdges J (benefit (singles y) (push y true f)) +
      weightedEdges J (benefit (singles y) (push y false f)) := by
  let d := fun i j => spin y i ^ 2 + spin y j ^ 2 - 2*spin y i*spin y j
  have he : (fun i j => benefit (singles y) (push y true f) i j +
      benefit (singles y) (push y false f) i j) = fun i j => d i j * (threshold*scalarNorm f) := by
    funext i j
    rw [h.bonus_pair]
    unfold d
    ring
  rw [← edge_add,he,edge_mul]
  unfold d
  rw [gradient_sum hg]
  linarith only [congrArg (fun x => threshold*x) (h.defect_mass J),
    mul_nonpos_of_nonpos_of_nonneg hq (mul_nonneg threshold_pos.le (scalarNorm_nn f))]

end Recolor

end Ohmic.Fock.Hard
