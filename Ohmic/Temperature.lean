module

public import Ohmic.HeatBudget
public import Ohmic.BosePhase

/-! The same hopping, well, cutoff and Ohmic strength over an interval of physical temperatures. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open QXY.Dipole

theorem interval {P : ℝ → Prop} (h : ∀ᶠ β in 𝓝[≥] (1:ℝ), P β) :
    ∃ B : ℝ, 1 < B ∧ ∀ β ∈ Set.Icc 1 B, P β := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨1+δ/2,by linarith,fun β hβ => hb ⟨?_,hβ.1⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hβ.1)]
  linarith [hβ.2]

theorem scaled_cost (p : Matter) {U β : ℝ} (hU : 0 < U)
    (h₂ : U ≤ 2*p.alpha*p.w) (hbp : 0 < β) :
    ((p.atBeta β).withU (β*U)).d.U <
      4*((p.atBeta β).withU (β*U)).alpha*((p.atBeta β).withU (β*U)).w := by
  change β*U < 4 * (p.atBeta β).alpha * (β*p.w)
  rw [(p.beta_parameters hbp).2.1]
  have ht : U < 4*p.alpha*p.w := by linarith only [hU,h₂]
  exact (mul_lt_mul_of_pos_left ht hbp).trans_eq (by ring)

theorem in_window {m : Matter} {c : Scheme m} {p : Matter} {β U ρ r : ℝ}
    (hs : (c.transport (p.atBeta β)).works rarity)
    (hb : Budget (c.transport (p.atBeta β)) ρ r)
    (hbp : 0 < β) (hU : 0 < U) (h₁ : U ≤ p.d.U) (h₂ : U ≤ 2*p.alpha*p.w) :
    phase ((p.withU U).atBeta β) (reward 192/4) (384*softness) r floorTwist (roof c ρ r) := by
  have hle : β*U ≤ (p.atBeta β).d.U := mul_le_mul_of_nonneg_left h₁ hbp.le
  have ht := hs.weaken (mul_pos hbp hU) hle
  have hl := order_at ht (hb.weaken (β*U)) (scaled_cost p hU h₂ hbp)
  rw [roof_weaken] at hl
  have he : (p.withU U).atBeta β = (p.atBeta β).withU (β*U) := rfl
  have hr : roof (c.transport (p.atBeta β)) ρ r = roof c ρ r := rfl
  rw [he,← hr]
  exact phase_of hl

theorem cold :
    ∃ (m : Matter) (B a η r b C : ℝ), 1 < B ∧ 0 < m.d.U ∧ 0 < a ∧ 0 < η ∧ 0 < r ∧
      0 < b ∧ 0 < C ∧ ∀ β ∈ Set.Icc 1 B, ∀ U : ℝ, 0 < U → U ≤ m.d.U →
        phase ((m.withU U).atBeta β) a η r b C := by
  obtain ⟨m,c,h,hc,hw⟩ := Scheme.choose_base (q:=rarity) (by norm_num [rarity])
  obtain ⟨ρ,r,hr,hb⟩ := common_budget h
  obtain ⟨B,hB,hβ⟩ := interval ((h.stable hc hw).and hb)
  let p := m.reference
  have hu : 0 < p.d.U := h.proper.well.spare.repels
  have hp : 0 < p.w := half_pos h.proper.low
  have hC : 0 < p.C := h.proper.cp
  have hα : 0 < p.alpha := by unfold Matter.alpha; positivity
  let u := min p.d.U (2*p.alpha*p.w)
  refine ⟨p.withU u,B,reward 192/4,384*softness,r,floorTwist,roof c ρ r,hB,
    lt_min hu (by positivity),div_pos (reward_pos 192) (by norm_num),
    mul_pos (by norm_num) soft_pos,hr,floorTwist_pos,by unfold roof; positivity,?_⟩
  intro β hI U hU hu'
  change U ≤ u at hu'
  have hbp := zero_lt_one.trans_le hI.1
  obtain ⟨hs,hb'⟩ := hβ β hI
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu'
  rw [replace_cost]
  exact in_window (p:=m.reference) hs hb' hbp hU h₁ h₂

end Micro

end Clock.Dyson

end Phase
end Ohmic
