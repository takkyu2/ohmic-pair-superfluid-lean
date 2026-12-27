module

public import Ohmic.PlaneRow

/-! Divergence of the row sum alongside the vanishing volume average. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Micro

open Classical

open QXY QXY.Ray QXY.Dipole

variable {m : Matter} {a η r b C : ℝ}

theorem row_grows (ha : 0 < a) (hη : η ≤ 1) (n : ℕ) :
    (n:ℝ) * a ≤ ((QXY.side n:ℝ)^2-1)*(a*(QXY.side n:ℝ)^(-η)) := by
  have hL : (1:ℝ) ≤ QXY.side n := by unfold QXY.side; norm_cast; omega
  have hl : 0 < (QXY.side n:ℝ) := lt_of_lt_of_le zero_lt_one hL
  have he : (QXY.side n:ℝ)⁻¹ ≤ (QXY.side n:ℝ)^(-η) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hη)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he ha.le)
    (sub_nonneg.mpr (one_le_pow₀ hL)))
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hl,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ ha.le
  simp only [QXY.side,Nat.cast_add,Nat.cast_ofNat]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem phase.diverge (h : phase m a η r b C) (ha : 0 < a) (hη : 0 < η) (hu : η ≤ 1) :
    rowOrder m a η :=
  ⟨h.row_lower ha hη,fun x => tendsto_atTop_mono
    (fun n => (row_grows ha hu n).trans (h.row_lower ha hη n (x n)))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const ha)⟩

end Ohmic.Phase.Clock.Dyson.Micro
