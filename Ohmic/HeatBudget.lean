module

public import Ohmic.HeatScheme
public import Ohmic.Power2

/-! One power-law exponent and one tilt radius on the temperature interval. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Dyson

theorem common_budget {m : Matter} {c : Scheme m} {q : ℝ} (h : c.works q) :
    ∃ ρ r : ℝ, 0 < r ∧ ∀ᶠ β in 𝓝[≥] (1:ℝ), Budget (c.transport (m.reference.atBeta β)) ρ r := by
  let J := (m.J + c.u)/2
  have hl : m.J < J := by unfold J; linarith [h.fixed.room]
  have hu : J < c.u := by unfold J; linarith [h.fixed.room]
  obtain ⟨ρ,hρ⟩ := reserve_exists hu
  have hR := radius_positive c.T hρ.1
  have hC := cost_pos c.T hρ.1
  let r := min (edgeRadius c.T ρ / 2) (1/(32*cost c.T ρ))
  have hp : 0 < r := by unfold r; positivity
  have hs : r < edgeRadius c.T ρ := (min_le_left ..).trans_lt (by linarith)
  have ht : 32 * cost c.T ρ * r ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right ..
  have hj : ∀ᶠ β in 𝓝[≥] (1:ℝ), β*m.J < J :=
    (continuous_id.mul continuous_const).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hl))
  refine ⟨ρ,r,hp,?_⟩
  filter_upwards [hj] with β hβ
  exact ⟨⟨hρ.1,(mul_le_mul_of_nonneg_left hβ.le (Real.exp_pos _).le).trans hρ.2⟩,hp,hs,ht⟩

end Dyson

end Clock

end Phase
end Ohmic
