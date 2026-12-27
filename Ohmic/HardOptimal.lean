module

public import Ohmic.HardGain

/-! An algebraic optimum for the local turn, including the boundary loss. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

def threshold := Real.sqrt 10 - 3

theorem threshold_pos : 0 < threshold := by
  unfold threshold
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),Real.sqrt_nonneg (10:ℝ)]

theorem threshold_eq : threshold^2 + 6*threshold = 1 := by
  unfold threshold
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

theorem optimizer : ∃ a : Angle, a.gain = 2*threshold ∧ a.lost ≤ threshold/2 := by
  let c := (Real.sqrt (1+threshold^2))⁻¹
  let v := threshold*c
  have hc : 0 < c := by unfold c; positivity
  have hv : 0 < v := mul_pos threshold_pos hc
  have he : c^2 + v^2 = 1 := by
    rw [show v=threshold*c by rfl,mul_pow,← one_add_mul]
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  let a : Angle := ⟨c,v,hc.le,hv.le,he⟩
  have hh : 6*threshold*c^2 = c^2 - v^2 := by
    unfold v
    linear_combination c^2*threshold_eq
  refine ⟨a,?_,?_⟩
  · change 4*c*v - 12*v^2 = 2*threshold
    rw [show 12*v^2 = 2*threshold*(c^2-v^2) by
      rw [← hh]; unfold v; ring]
    have hv0 : v = threshold*c := rfl
    linear_combination 2*threshold*he + 4*c*hv0
  change 6*(1-c) ≤ threshold/2
  have h0 : c ≤ 1 := a.c_le
  have h1 : 12*threshold*c^2 ≤ 1+c := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 threshold_pos.le
  have h3 : 12*v^2 ≤ threshold*(1+c) := by
    unfold v
    linarith only [h2]
  apply le_of_mul_le_mul_right _ (show 0 < 1+c by positivity)
  linarith only [he,h3]

variable {i j : V} {f : Basis V n → ℝ} {S : Set V}

def benefit (S : Set V) (f : Basis V n → ℝ) (i j : V) :=
  if i ∈ S ∨ j ∈ S then
    2*threshold*diag f i j - if i ∈ S ∧ j ∈ S then 0 else threshold/2*scalarNorm f
  else 0

theorem benefit_sym (S : Set V) (f : Basis V n → ℝ) (i j : V) :
    benefit S f i j = benefit S f j i := by
  simp only [benefit,diag_sym f i j,or_comm (a:=i ∈ S),and_comm (a:=i ∈ S)]

theorem benefit_turn {a : Angle} (ha : a.gain = 2*threshold) (hb : a.lost ≤ threshold/2)
    (h : Lattice J 4) (he : J i j = 1) (hf : Pure f) (hi : i ∈ S) (hfi : Fixed f i)
    (hfj : j ∈ S → Fixed f j) :
    score J f + benefit S f i j ≤ score J (a.turn i j f) := by
  by_cases hj : j ∈ S
  · have h' := a.improve h he hf hfi (b:=0) (fun l => ((hfj hj).no_move l).le)
    simpa [benefit,hi,hj,ha] using h'
  have h' := a.improve h he hf hfi (move_le f j)
  rw [ha] at h'
  simp only [benefit,hi,hj,true_or,and_false,ite_true,ite_false]
  linarith only [h',mul_le_mul_of_nonneg_right hb (scalarNorm_nn f)]

end Ohmic.Fock.Hard
