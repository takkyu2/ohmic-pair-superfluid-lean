module

public import Ohmic.HardTrial

/-! The sum of the two edge bonuses is the squared difference of the chosen signs. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ} {x y : Basis V (equal k)} {f : Basis V (equal k) → ℝ}
  {r : V → ℝ} {i j : V}

theorem sq_total (x : Basis V (equal k)) :
    ∑ i, spin x i ^ 2 = 2*(k - pairs x) := by
  have he (i : V) : spin x i ^ 2 = totalAt x i - 2*(N x true i*N x false i) := by
    simp only [spin,totalAt]
    rcases N_bits x true i with h|h <;> rcases N_bits x false i with g|g <;>
      norm_num [h,g]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,count_total,pairs]
  ring

theorem square_cost (x : Basis V (equal k)) (i : V) (h : spin x i ≠ 0) :
    totalAt x i = 1 := by
  unfold spin at h
  unfold totalAt
  rcases N_bits x true i with a|a <;> rcases N_bits x false i with b|b <;>
    simp [a,b] at h ⊢

theorem square_singles (h : Same x y) (hi : spin y i ≠ 0) : totalAt x i = 1 :=
  square_cost x i (by intro hh; have hh' := h i; rw [hh] at hh'; exact hi (by nlinarith))

namespace Recolor
variable (h : Recolor r y f)
include h

theorem touching (ht : spin y i ≠ 0 ∨ spin y j ≠ 0) :
    diag (push y true f) i j + diag (push y false f) i j =
      (1-spin y i * spin y j)*scalarNorm f := by
  rw [h.diag_push,h.diag_push,scalarNorm,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  rw [← add_mul,sum_diff (h.same hx)]
  rcases ht with hi|hj
  · rw [square_singles (h.same hx) hi]
    ring
  rw [square_singles (h.same hx) hj]
  ring

theorem bonus_pair (i j : V) :
    benefit (singles y) (push y true f) i j + benefit (singles y) (push y false f) i j =
      threshold*(spin y i ^ 2 + spin y j ^ 2 - 2*spin y i*spin y j)*scalarNorm f := by
  have hs (l : V) : l ∈ singles y ↔ spin y l ≠ 0 := Iff.rfl
  simp only [benefit,hs,h.norm]
  by_cases hi : spin y i = 0
  · by_cases hj : spin y j = 0
    · simp [hi,hj]
    have ht := h.touching (i:=i) (.inr hj)
    rw [hi,zero_mul,sub_zero] at ht
    rw [(spin_values y j).resolve_left hj]
    simp [hi,hj]
    linarith only [congrArg (fun x => threshold*x) ht]
  have ht := h.touching (j:=j) (.inl hi)
  rw [(spin_values y i).resolve_left hi]
  by_cases hj : spin y j = 0
  · rw [hj,mul_zero,sub_zero] at ht
    simp [hi,hj]
    linarith only [congrArg (fun x => threshold*x) ht]
  rw [(spin_values y j).resolve_left hj]
  simp [hi,hj]
  linarith only [congrArg (fun x => threshold*x) ht]

theorem defect_mass (J : V → V → ℝ) :
    (∑ i, spin y i ^ 2) * scalarNorm f = 2*((k:ℝ)*scalarNorm f-(model J (equal k)).scalarCost f) := by
  simp only [scalarNorm,scalarCost,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  have he : ∑ i, spin y i ^ 2 = ∑ i, spin x i ^ 2 :=
    Finset.sum_congr rfl (fun i _ => (h.same hx i).symm)
  rw [he,sq_total]
  simp only [model]
  ring

end Recolor

end Ohmic.Fock.Hard
