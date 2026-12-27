module

public import Ohmic.Pinning

/-! One scale controls the whole thermal period and the sum of the exceptional blocks. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

/-- The number of intervals is b², the bath energy b⁸.
The mesh is refined *after* choosing b. -/
def bins (b : ℕ) := b^2
def strength (b : ℕ) := (b:ℝ)^4
def envelope (T : ℝ) := Real.exp (17*T^2+1)

variable {b n : ℕ} {T : ℝ}

instance bins_ne [NeZero b] : NeZero (bins b) := ⟨pow_ne_zero _ (NeZero.ne b)⟩

theorem cast_bins (b : ℕ) : (bins b : ℝ) = (b : ℝ)^2 := by simp [bins]

structure Range (b n : ℕ) (T : ℝ) : Prop where
  pos : 0 < b
  t : 0 < T
  ample : 32*T ≤ b
  mesh : fine (strength b) (bins b) n

theorem envelope_pos (T : ℝ) : 0 < envelope T := Real.exp_pos _

theorem mass_pos (B T : ℝ) : 0 < massPrice B T := Real.exp_pos _

theorem full_nn (C B T : ℝ) : 0 ≤ fullCost C B T :=
  mul_nonneg (mass_pos _ _).le (sq_nonneg _)

namespace Range

theorem one (h : Range b n T) : 1 ≤ (b:ℝ) := by exact_mod_cast h.pos

theorem bp (h : Range b n T) : 0 < (b:ℝ) := by exact_mod_cast h.pos

theorem cp (h : Range b n T) : 0 < strength b := pow_pos h.bp _

theorem intervals (h : Range b n T) : 0 < (bins b : ℝ) := by rw [cast_bins]; exact pow_pos h.bp _

theorem normal (h : Range b n T) : Regime (strength b) (bins b) T n :=
  ⟨h.cp,h.intervals,h.t.le,h.ample.trans (le_self_pow₀ h.one (by decide : 4 ≠ 0)),h.mesh⟩

theorem tilted (h : Range b n T) : Regime (strength b) (bins b) (b*T) n := by
  refine ⟨h.cp,h.intervals,(mul_pos h.bp h.t).le,?_,h.mesh⟩
  have hm := mul_le_mul_of_nonneg_left h.ample h.bp.le
  exact (show 32*(b*T) ≤ (b:ℝ)^2 by linarith only [hm]).trans
    (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4))

theorem cheap (h : Range b n T) : endPrice (strength b) T * (b:ℝ)^3 ≤ 1/2 := by
  have hb := h.bp
  unfold endPrice strength
  field_simp
  linarith only [h.ample]

theorem bulk (h : Range b n T) :
    fullCost (strength b) (bins b) T ^ bins b ≤ envelope T := by
  let L := endPrice (strength b) T
  have hh : 0 ≤ L := h.normal.ep
  have hc : L * (b:ℝ)^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 3)) hh).trans h.cheap
  have he : 1 + L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
    (mass_pos (bins b) T).le
  refine (pow_le_pow_left₀ (full_nn ..) hu (bins b)).trans ?_
  rw [massPrice,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,envelope,Real.exp_le_exp,
    cast_bins]
  have hb := h.bp
  push_cast
  rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
  linarith only [hc]

theorem few (h : Range b n T) :
    (openCost (strength b) (bins b) T +
      fullCost (strength b) (bins b) (b*T)) ≥ 0 := by
  have he := h.normal.ep
  exact add_nonneg (mul_nonneg (mass_pos _ _).le (by positivity)) (full_nn ..)

theorem base (h : Range b n T) : 1 ≤ fullCost (strength b) (bins b) T := by
  have hp := h.intervals
  have he := h.normal.ep
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_exp_iff.mpr (by positivity)
  exact one_le_pow₀ (by linarith)

theorem scale_mass (h : Range b n T) :
    massPrice (bins b) T ≤ Real.exp (17*T^2) := by
  rw [massPrice,cast_bins,Real.exp_le_exp]
  exact div_le_self (by positivity) (one_le_pow₀ h.one)

theorem rare (h : Range b n T) :
    (openCost (strength b) (bins b) T +
      fullCost (strength b) (bins b) (b*T) / (b:ℝ)^3) * (b:ℝ)^3 ≤
        4 * Real.exp (17*T^2) := by
  let L := endPrice (strength b) T
  have he : 0 ≤ L := h.normal.ep
  have hg : L ≤ 1/2 := h.normal.eps
  have hb := h.bp
  have hw : (2*L+L^2) * (b:ℝ)^3 ≤ 3/2 := by
    have := mul_le_mul_of_nonneg_right (show 2*L+L^2 ≤ 3*L by nlinarith)
      (pow_nonneg hb.le 3)
    have hq : L * (b:ℝ)^3 ≤ 1/2 := h.cheap
    linarith only [this,hq]
  have hf : (1+endPrice (strength b) (b*T))^2 ≤ 5/2 := by
    nlinarith [h.tilted.ep,h.tilted.eps]
  have hd : massPrice (bins b) (b*T) = Real.exp (17*T^2) := by
    rw [massPrice,cast_bins]
    congr 1
    field_simp
  rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb.ne'),openCost,fullCost,hd,mul_assoc]
  have h₁ := mul_le_mul h.scale_mass hw (by positivity) (Real.exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_left hf (Real.exp_pos (17*T^2)).le
  unfold L at *
  linarith only [h₁,h₂]

end Range

end Clock

end Phase
end Ohmic
