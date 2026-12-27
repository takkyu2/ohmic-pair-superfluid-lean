module

public import Ohmic.Bose

/-! A multiplicative bound for every normalized matrix element in the common window. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

variable {B n : ℕ} [NeZero B] {d : Well} {v : ℝ} {N : Numbers B n}

omit [NeZero B] in
theorem admitted.zero_band (h : d.admitted N) : d.innerBand N 0 := by
  intro s a
  rw [zero_pow (by decide),zero_mul]
  exact_mod_cast (h s a).1

variable (hd : d.Proper) (ha : d.admitted N) (hi : d.innerBand N v) (hv : 0 ≤ v)
    (hu : v ≤ 1)
include hd ha hi hv

omit [NeZero B] in
theorem matrix_estimate (s a z) : d.factor N s a z ∈ Set.Icc v 1 := by
  have hν : 0 < (d.ν:ℝ) := by exact_mod_cast hd.pos
  have hl : v^2 ≤ ((max (N s a) (N s z) : ℤ):ℝ) / (d.ν:ℝ) := by
    rw [le_div_iff₀ hν]
    exact (hi s a).trans (by exact_mod_cast le_max_left (N s a) (N s z))
  have hh : ((max (N s a) (N s z) : ℤ):ℝ) / (d.ν:ℝ) ≤ 1 := by
    rw [div_le_one hν]
    exact_mod_cast max_le (ha s a).2 (ha s z).2
  refine ⟨?_,?_⟩
  · exact (Real.sqrt_sq hv).symm.le.trans (Real.sqrt_le_sqrt hl)
  exact (Real.sqrt_le_sqrt hh).trans_eq Real.sqrt_one

include hu

omit hu [NeZero B] in
theorem step_estimate (u : Stamp B n) (z : Slot) :
    d.oneStep N u z ∈ Set.Icc (v^deg z) 1 := by
  cases z with
  | none => simp [oneStep,deg]
  | some m => simpa [oneStep,deg] using matrix_estimate hd ha hi hv m.1 (prior u) (later u)

theorem seam_estimate (s) : d.seam N s ∈ Set.Icc v 1 := by
  unfold seam
  split
  · exact ⟨hu,le_rfl⟩
  exact matrix_estimate hd ha hi hv _ _ _

theorem source_estimate : d.sourceFactor N ∈ Set.Icc (v^2) 1 := by
  have h₁ := seam_estimate hd ha hi hv hu true
  have h₂ := seam_estimate hd ha hi hv hu false
  unfold sourceFactor
  rw [sq]
  exact ⟨mul_le_mul h₁.1 h₂.1 hv (hv.trans h₁.1),
    (mul_le_of_le_one_left (hv.trans h₂.1) h₁.2).trans h₂.2⟩

omit hu [NeZero B] in
theorem leg_estimate (x : Stream B n) : d.leg N x ∈ Set.Icc (v^visits x) 1 := by
  have he : visits x = ∑ u : Stamp B n, deg (x u.1 u.2) := by
    simp only [visits,Fintype.sum_prod_type]
  have hh (u : Stamp B n) := step_estimate hd ha hi hv u (x u.1 u.2)
  rw [leg,he,← Finset.prod_pow_eq_pow_sum]
  exact ⟨prod_le_prod₀ (fun _ _ => pow_nonneg hv _) (fun u _ => (hh u).1),
    le_trans (prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun u _ => (pow_nonneg hv _).trans (hh u).1)
      (fun u _ => (hh u).2)) (by simp)⟩

end Well

end Clock

end Phase
end Ohmic
