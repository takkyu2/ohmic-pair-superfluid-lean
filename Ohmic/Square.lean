module

public import Ohmic.Binding
public import Ohmic.Harmonic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! Square tori and rational certificates for a strictly positive adiabatic repulsion. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Net Laplace

variable {V : Type} [Fintype V] {J : V → V → ℝ} {z p t u : ℝ}

abbrev Square (L : ℕ) := ZMod L × ZMod L
def steps (L : ℕ) : Finset (Square L) :=
  {(1,0),(-1,0),(0,1),(0,-1)}

def square (L : ℕ) (x y : Square L) : ℝ := if y - x ∈ steps L then 1 else 0

variable {L : ℕ}

theorem steps_card (h : 3 ≤ L) : (steps L).card = 4 := by
  let : Fact (1 < L) := ⟨by omega⟩
  have he : (1:ZMod L) ≠ -1 := by
    intro he
    have h2 : (↑(2:ℕ) : ZMod L) = 0 := by norm_num; rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp he
    have hl := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp h2)
    omega
  simp [steps,he,Finset.card_insert_of_notMem]

theorem square_regular [NeZero L] (h : 3 ≤ L) : Lattice (square L) 4 := by
  let : Fact (1 < L) := ⟨by omega⟩
  constructor
  · intro i j
    unfold square
    split <;> simp
  · intro i
    simp [square,steps,Prod.ext_iff]
  · intro i j
    have he (x : Square L) : -x ∈ steps L ↔ x ∈ steps L := by
      simp only [steps,Finset.mem_insert,Finset.mem_singleton,neg_eq_iff_eq_neg]
      simp [Prod.ext_iff]
      tauto
    rw [square,square,← neg_sub j i]
    simp only [he]
  · intro i
    have he := Equiv.sum_comp (Equiv.subRight i) (fun x => if x ∈ steps L then (1:ℝ) else 0)
    change (∑ j, if j - i ∈ steps L then (1:ℝ) else 0) = 4
    apply he.trans
    simp [steps_card h]

theorem certified_one [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    (h : Lattice J 4) :
    (202598:ℝ)/100000 ≤ binding J 2 (1/100000) (4*A 2 (1/100000)) / A 2 (1/100000) := by
  apply le_trans _ (h.certified (by norm_num) (by norm_num) (by norm_num)
    (d := 30/100000) (by norm_num) (by norm_num) (q_fine (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num))
  norm_num [certificate,residue,singleBound,singleAt,J0,spare,sharp,crude,Real.rpow_ofNat]

theorem certified_two [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    (h : Lattice J 4) :
    (150705:ℝ)/100000 ≤ binding J 4 (1/1000) (2*A 4 (1/1000)) / A 4 (1/1000) := by
  apply le_trans _ (h.certified (by norm_num) (by norm_num) (by norm_num)
    (d := 21/1000) (by norm_num) (by norm_num) (q_fine (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num))
  norm_num [certificate,residue,singleBound,singleAt,J0,spare,sharp,crude,Real.rpow_ofNat]

theorem square_examples [NeZero L] (h : 3 ≤ L) :
    (202598:ℝ)/100000 ≤ binding (square L) 2 (1/100000) (4*A 2 (1/100000)) / A 2 (1/100000) ∧
    (150705:ℝ)/100000 ≤ binding (square L) 4 (1/1000) (2*A 4 (1/1000)) / A 4 (1/1000) := by
  let : Fact (1 < L) := ⟨by omega⟩
  exact ⟨certified_one (square_regular h),certified_two (square_regular h)⟩

end Fock
end Ohmic
