module

public import Ohmic.HeatParameters

/-! Common graph and analytic bounds under a small change of inverse temperature. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Scheme

variable {m : Matter} {c : Scheme m} {q : ℝ}

def transport (c : Scheme m) (p : Matter) : Scheme p :=
  ⟨c.s,c.N,c.K,c.a,c.f,c.v,c.L,c.u,c.T,c.r,c.η,c.θ,c.ε,c.W⟩

theorem works.transport {β : ℝ} (h : c.works q) (hb : 1 ≤ β)
    (hl : β ≤ 2) (hj : β*m.J < c.u)
    (hd : (m.d.spare.scale β).Window (holeRange (2*c.K+1)) c.v c.η)
    (hc : (m.reference.atBeta β).C^2 / (1-(m.reference.atBeta β).w) ≤
      strong m.b^2 / (1-c.W)) :
    (c.transport (m.reference.atBeta β)).works q := by
  have hp : 0 < β := zero_lt_one.trans_le hb
  have hw := h.proper.low
  have hC : strong m.b ≤ Real.sqrt β * m.C := by
    have hs : 1 ≤ Real.sqrt β := (Real.one_le_sqrt.mpr hb)
    exact h.fixed.power.trans (le_mul_of_one_le_left h.proper.cp.le hs)
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2] with k hk
  filter_upwards [hk] with n hn
  have hf := hn.fixed
  refine ⟨⟨hj,hf.cutoff,hd,fun i => ?_,hc,hC,hf.small,hf.tiny,hf.gap,hf.odds⟩,
    hn.time,?_⟩
  · obtain ⟨u⟩ := hf.prices i
    exact ⟨⟨u.regular,u.high,u.first,u.second,u.budget,u.low_eq,u.high_eq⟩⟩
  · have hb' : m.J ≤ β*m.J := le_mul_of_one_le_left h.proper.jump.le hb
    exact hn.ready.change (x:=β*m.J) (y:=β*(m.w/2)) hb' hj.le
      (by positivity) (by nlinarith)

theorem works.stable (h : c.works q) (hc : m.C = strong m.b) (hw : c.W = m.w) :
    ∀ᶠ β in 𝓝[≥] (1:ℝ), (c.transport (m.reference.atBeta β)).works q := by
  have hj : ∀ᶠ β in 𝓝[≥] (1:ℝ), β*m.J < c.u :=
    (continuous_id.mul continuous_const).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using h.fixed.room))
  filter_upwards [hj,h.fixed.weight.margin,Matter.reference_bound h.proper hc,
    self_mem_nhdsWithin,(gt_mem_nhds (by norm_num : (1:ℝ) < 2)).filter_mono
      nhdsWithin_le_nhds] with β hj hd he hb hl
  exact h.transport hb hl.le hj hd (by rw [hw]; exact he)

end Scheme

end Clock

end Phase
end Ohmic
