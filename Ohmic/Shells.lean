module

public import Ohmic.TiltBound
public import Ohmic.Rare
public import QXY.Coordinate

/-! A linear shell bound on the periodic square and its harmonic sum. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open QXY.Dipole

variable {n : ℕ}

def foldSign (x : Coord n) := decide (x.val ≤ side n - x.val)

theorem fold_inj (x y : Coord n) (hr : rad x = rad y)
    (hf : foldSign x = foldSign y) : x = y := by
  apply ZMod.val_injective
  have hx := x.val_lt
  have hy := y.val_lt
  unfold rad at hr
  simp [foldSign] at hf
  omega

def shellCode (x : Site n) : ℕ × Bool × Bool × Bool :=
  (min (rad x.1) (rad x.2),decide (rad x.1 ≤ rad x.2),foldSign x.1,foldSign x.2)

def shell (n k : ℕ) := univ.filter (fun x : Site n => R x = k)

theorem shell_bound (n k : ℕ) : (shell n k).card ≤ 8 * (k+1) := by
  have h : (shell n k).card ≤
      (range (k+1) ×ˢ (univ : Finset (Bool × Bool × Bool))).card := by
    refine card_le_card_of_injOn shellCode ?_ ?_
    · intro x hx
      have ht := (mem_filter.mp hx).2
      unfold R at ht
      exact mem_product.mpr ⟨mem_range.mpr (by simp only [shellCode]; omega),mem_univ _⟩
    intro x hx y hy hxy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    unfold R at h₁ h₂
    simp [shellCode] at hxy
    exact Prod.ext (fold_inj _ _ (by omega) hxy.2.2.1) (fold_inj _ _ (by omega) hxy.2.2.2)
  simp only [card_product,card_range,card_univ,Fintype.card_prod,Fintype.card_bool] at h
  omega

def shellCost (d r : ℕ) : ℝ := if r < d then (((r:ℝ)+1)⁻¹)^2 else 0

theorem shell_nn (d r : ℕ) : 0 ≤ shellCost d r := by
  unfold shellCost
  split <;> positivity

theorem shell_sum (n d : ℕ) :
    ∑ x : Site n, shellCost d (R x) ≤ 8 * series d := by
  have h (r : ℕ) : shellCost d r =
      ∑ k ∈ range d, if r = k then (((k:ℝ)+1)⁻¹)^2 else 0 := by
    rw [sum_ite_eq]
    simp [shellCost]
  simp only [h]
  rw [sum_comm,series,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : ((shell n k).card:ℝ) ≤ 8 * ((k:ℝ)+1) := by exact_mod_cast shell_bound n k
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  field_simp

end Clock.Dyson

end Phase
end Ohmic
