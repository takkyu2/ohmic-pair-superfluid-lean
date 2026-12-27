module

public import Ohmic.BoseUpper

/-! Picking one finite occupation cutoff and positive interaction after the bath and hopping tests. -/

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

variable {D : ℕ} {η v : ℝ}

structure Window (d : Well) (D : ℕ) (v η : ℝ) : Prop where
  proper : d.Proper
  vpos : 0 ≤ v
  vle : v ≤ 1
  enough : ∃ H : ℕ, H ≤ d.ν + 1 ∧ (H:ℝ)+D+v^2*d.ν ≤ d.ν ∧
    η * denom d.γ ^ 2 ≤ (∑ i ∈ range H, upper d.γ (i+(D+2)))^2 *
      Real.exp (-(d.U * d.ν^2)) * v^2

theorem window_exists (hv : 0 < v) (hu : v < 1) (he : η < v^2) (D : ℕ) :
    ∃ d : Well, d.Window D v η := by
  have hp : ∀ᶠ l : ℝ in 𝓝[<] 1, η < l^2 * v^2 := by
    have ht : Continuous (fun l : ℝ => l^2*v^2) := by fun_prop
    exact ht.continuousWithinAt.eventually (lt_mem_nhds (by simpa using he))
  have hpos : ∀ᶠ l : ℝ in 𝓝[<] 1, 0 < l :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨l,hl,hl',hp'⟩ := (eventually_mem_nhdsWithin.and (hpos.and hp)).exists
  change l < 1 at hl
  obtain ⟨γ,hg,H,hH⟩ := upper_window hl (D+2)
  have hz := denom_pos hg
  have hh : η * denom γ ^ 2 < (∑ i ∈ range H, upper γ (i+(D+2)))^2 * v^2 := by
    refine (mul_lt_mul_of_pos_right hp' (pow_pos hz 2)).trans_le ?_
    rw [mul_right_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hH.le _) (sq_nonneg _)
  have hg₁ : 0 < 1 - v^2 := by nlinarith
  obtain ⟨ν,hν⟩ := exists_nat_gt (max 2 (((H:ℝ)+D)/(1-v^2)))
  obtain ⟨hν₁,hν₂⟩ := max_lt_iff.mp hν
  have hb := (div_lt_iff₀ hg₁).mp hν₂
  have hHν : H ≤ ν+1 := by
    have : (H:ℝ) ≤ ν := by nlinarith [show 0 ≤ v^2*(ν:ℝ) by positivity,show 0 ≤ (D:ℝ) by positivity]
    exact (Nat.cast_le (α:=ℝ) |>.mp this).trans (Nat.le_succ _)
  let G (U : ℝ) := (∑ i ∈ range H, upper γ (i+(D+2)))^2 *
      Real.exp (-(U*(ν:ℝ)^2)) * v^2
  have hG : Continuous G := by unfold G; fun_prop
  have hU₁ : ∀ᶠ U in 𝓝[>] (0:ℝ), U * (ν:ℝ)^2 < γ :=
    (continuous_id.mul continuous_const).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hg))
  have hU₂ : ∀ᶠ U in 𝓝[>] (0:ℝ), η * denom γ ^ 2 < G U :=
    hG.continuousWithinAt.eventually (lt_mem_nhds (by simpa [G] using hh))
  obtain ⟨U,hU,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and (hU₁.and hU₂)).exists
  refine ⟨⟨ν,γ,U⟩,⟨⟨?_,hg,hU,h₁⟩,hv.le,hu.le,H,hHν,?_,h₂.le⟩⟩
  · change 2 ≤ ν
    exact_mod_cast hν₁.le
  change (H:ℝ) + D + v^2*ν ≤ ν
  linarith

end Well

end Clock

end Phase
end Ohmic
