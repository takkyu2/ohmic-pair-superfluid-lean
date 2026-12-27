module

public import Ohmic.CapPhase

/-! A quantitative lower bound for the planar equal-time structure factor, excluding coincident points. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Micro

open Classical

open QXY QXY.Ray QXY.Dipole

open Finset

theorem explicit :
    499/1000 < reward 192/4 ∧ 384*softness < 1/2048 ∧ 133/100 < floorTwist := by
  have hs : softness ≤ 1/1000000 := div_le_div_of_nonneg_right rare_small (by norm_num)
  have hl := Real.add_one_le_exp (-softness*(2*(192:ℝ)+8))
  have ht := Real.add_one_le_exp (-softness*(2*(8:ℝ)+8))
  unfold floorTwist reward
  norm_num at hl ht ⊢
  exact ⟨by linarith only [hs,hl],by linarith only [hs],by linarith only [hs,ht]⟩

variable {m : Matter} {a η r b C : ℝ}

theorem phase.row_lower (h : phase m a η r b C) (ha : 0 < a) (hη : 0 < η)
    (n : ℕ) (x : Site n) :
    ((QXY.side n:ℝ)^2-1) * (a*(QXY.side n:ℝ)^(-η)) ≤ planeRow m n x := by
  let z := a*(QXY.side n:ℝ)^(-η)
  have hh (y : Site n) : z - (if y=x then z else 0) ≤
      (if y=x then 0 else pairCorr (planeB n) (planeA n) m x y) := by
    by_cases hy : y=x
    · simp [hy]
    simp only [hy,ite_false,sub_zero]
    have hd : 1 + R (y-x) ≤ QXY.side n := by
      have := QXY.R_size (y-x)
      unfold QXY.side at *
      omega
    refine le_trans ?_ (h.2.2.2.1 n x y (Ne.symm hy)).1.1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast hd) (neg_nonpos.mpr hη.le)) ha.le
  have hs := sum_le_sum (s:=univ) (fun y _ => hh y)
  simp only [sum_sub_distrib,sum_const,card_univ,size_plane,nsmul_eq_mul,sum_ite_eq',
    mem_univ,ite_true,Nat.cast_pow] at hs
  rw [sub_mul,one_mul]
  exact hs

end Ohmic.Phase.Clock.Dyson.Micro
