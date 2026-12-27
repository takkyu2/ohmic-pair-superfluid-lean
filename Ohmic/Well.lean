module

public import Ohmic.WellSum
public import Ohmic.Slope

/-! Positive static mixed increment on every background and a unique interior minimum. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

/-- A finite Bose cutoff and one strictly convex on-site well. -/
structure Well where
  ν : ℕ
  γ : ℝ
  U : ℝ

namespace Well

variable (d : Well)

structure Proper : Prop where
  room : 2 ≤ d.ν
  warm : 0 < d.γ
  repels : 0 < d.U
  small : d.U * d.ν^2 < d.γ

def shape (d : Well) (i j : ℝ) :=
  d.γ * (((d.ν:ℝ)-1-i)^2 + ((d.ν:ℝ)-1-j)^2) + d.U * i * j

theorem increment (i j : ℝ) : d.shape (i+1) (j+1) + d.shape i j -
    d.shape (i+1) j - d.shape i (j+1) = d.U := by unfold shape; ring

variable {d} (h : d.Proper)
include h

theorem Proper.pos : 0 < d.ν := by have := h.room; omega

theorem Proper.confines : d.U < d.γ := by
  have h₁ : (1:ℝ) ≤ d.ν := by exact_mod_cast h.pos
  exact lt_of_le_of_lt (le_mul_of_one_le_right h.repels.le (one_le_pow₀ h₁)) h.small

theorem Proper.curvature {i j : ℝ} (hi : i ≠ 0 ∨ j ≠ 0) :
    0 < d.γ * (i^2+j^2) + d.U*i*j := by
  have hh : 0 < i^2 + j^2 := by rcases hi with hi|hi <;> positivity
  nlinarith only [mul_pos h.warm hh,mul_pos (sub_pos.mpr h.confines) hh,
    mul_nonneg h.repels.le (sq_nonneg (i+j))]

theorem Proper.bottom (i j : ℕ) (hi : i+1 ≠ d.ν ∨ j+1 ≠ d.ν) :
    d.shape ((d.ν:ℝ)-1) ((d.ν:ℝ)-1) < d.shape i j := by
  have hc (m : ℕ) (hm : m+1 ≠ d.ν) : 1 ≤ ((d.ν:ℝ)-1-m)^2 := by
    rcases lt_or_gt_of_ne hm with h₁|h₁
    · have : (m:ℝ)+1+1 ≤ d.ν := by exact_mod_cast h₁
      nlinarith [sq_nonneg ((d.ν:ℝ)-1-m-1)]
    have : (d.ν:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast h₁
    nlinarith [sq_nonneg ((d.ν:ℝ)-1-m+1)]
  have he : (1:ℝ) ≤ ((d.ν:ℝ)-1-i)^2 + ((d.ν:ℝ)-1-j)^2 := by
    rcases hi with hi|hi
    · exact (hc _ hi).trans (le_add_of_nonneg_right (sq_nonneg _))
    exact (hc _ hi).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hr : (2:ℝ) ≤ d.ν := by exact_mod_cast h.room
  have hu := mul_le_mul_of_nonneg_left (show ((d.ν:ℝ)-1)^2 ≤ (d.ν:ℝ)^2 by nlinarith) h.repels.le
  unfold shape
  have := h.repels
  nlinarith only [hu,h.small,mul_le_mul_of_nonneg_left he h.warm.le,
    show 0 ≤ d.U*i*j by positivity]

end Well

end Clock

end Phase
end Ohmic
