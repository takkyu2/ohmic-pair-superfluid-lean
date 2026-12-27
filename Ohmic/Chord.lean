module

public import Ohmic.Retain

/-! Factor every Fourier deficit into the elementary chord cost and a squared geometric sum. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

def increment (k : ℕ) := 1 - (Phase.root k 1).re

def chord (k : ℕ) (j : ℤ) := ‖∑ i ∈ range j.natAbs, (Phase.root k 1)^i‖^2

theorem chord_nn (k : ℕ) (j : ℤ) : 0 ≤ chord k j := sq_nonneg _

theorem chord_le (k : ℕ) (j : ℤ) : chord k j ≤ (j:ℝ)^2 := by
  have h : ‖∑ i ∈ range j.natAbs, (Phase.root k 1)^i‖ ≤ |(j:ℝ)| := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_pow,AddChar.norm_apply]
  rw [chord,← sq_abs (j:ℝ)]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem circle_chord {z : ℂ} (hz : ‖z‖ = 1) : ‖z-1‖^2 = 2*(1-z.re) := by
  have h : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith

theorem increment_pos {k : ℕ} (hk : 0 < k) : 0 < increment k := by
  have hn : Phase.root k 1 ≠ 1 := by
    intro h
    have hz : (1:Mesh k) = 0 :=
      (AddChar.IsPrimitive.zmod_char_eq_one_iff _ (ZMod.isPrimitive_stdAddChar _) _).mp h
    rw [ZMod.one_eq_zero_iff] at hz
    omega
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  rw [circle_chord (AddChar.norm_apply _ _)] at h
  unfold increment
  linarith

theorem chord_exact (k : ℕ) (j : ℤ) :
    1 - cs ((Phase.root k)^j) 1 = increment k * chord k j := by
  have he : cs ((Phase.root k)^j) 1 = ((Phase.root k 1)^j.natAbs).re := by
    rw [← _root_.pow_apply,← zpow_natCast]
    rcases Int.natAbs_eq j with h|h
    · conv_lhs => rw [h]
      rfl
    conv_lhs => rw [h]
    simp only [cs,zpow_neg,AddChar.inv_apply,AddChar.map_neg_eq_conj,Complex.conj_re]
  have h := congrArg (fun z : ℂ => ‖z‖^2) (geom_sum_mul (Phase.root k 1) j.natAbs)
  simp only [norm_mul,mul_pow,circle_chord (AddChar.norm_apply (Phase.root k) 1),
    circle_chord (show ‖(Phase.root k 1)^j.natAbs‖ = 1 by simp [AddChar.norm_apply])] at h
  rw [he,increment,chord]
  linarith

end Clock.Dyson

end Phase
end Ohmic
