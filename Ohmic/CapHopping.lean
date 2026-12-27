module

public import Ohmic.PlaneDiverge
public import Ohmic.CapTrace

/-! A common temperature interval down to arbitrarily small one-particle hopping. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Micro

open Classical

open QXY QXY.Ray QXY.Dipole

theorem family :
    ∃ (m : Matter) (B a η r b C : ℝ), 1 < B ∧ 2 ≤ m.d.ν ∧ 0 < m.d.U ∧
      499/1000 < a ∧ 0 < η ∧ η < 1/2048 ∧ 0 < r ∧ 133/100 < b ∧ 0 < C ∧
      Tendsto (fun n => (m.atCap n).hopping / m.w) atTop (𝓝 0) ∧
      ∀ n : ℕ, m.d.ν ≤ n → ∀ U : ℝ, 0 < U → U*n^2 ≤ m.d.U*m.d.ν^2 →
        let p := (m.atCap n).withU U
        microscopic p ∧ ∀ β ∈ Set.Icc 1 B,
          unscaled p β ∧ modesAt p β ∧ phase (p.atBeta β) a η r b C ∧
          rowOrder (p.atBeta β) a η := by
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
    h.proper.well.room,lt_min hu (by positivity),explicit.1,
    mul_pos (by norm_num) soft_pos,explicit.2.1,hr,explicit.2.2,by unfold roof; positivity,
    Matter.small_hopping _,?_⟩
  intro n hn U hU hu'
  change p.d.ν ≤ n at hn
  change U*n^2 ≤ u*p.d.ν^2 at hu'
  have h₁ : U*n^2 ≤ p.d.U*p.d.ν^2 :=
    hu'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
  have h₂ : U ≤ 2*p.alpha*p.w :=
    (base_cap (p:=p.withU u) hn hU h.proper.well.pos hu').trans (min_le_right ..)
  let x := (p.atCap n).withU U
  have hall (β : ℝ) (hi : β ∈ Set.Icc 1 B) :
      phase (x.atBeta β) (reward 192/4) (384*softness) r floorTwist (roof c ρ r) :=
    enlarged (p:=p) (hβ β hi).1 (hβ β hi).2 (zero_lt_one.trans_le hi.1) hn hU h₁ h₂
  have h₀ : microscopic x := by
    have he : x.atBeta 1 = x := by simp [Matter.atBeta,Well.scale]
    simpa only [he] using (hall 1 ⟨le_rfl,hB.le⟩).1
  exact ⟨h₀,fun β hi => ⟨unscaled_of (m:=x) hp (zero_lt_one.trans_le hi.1),
    modesAt_of (p:=x) hp (zero_lt_one.trans_le hi.1),hall β hi,
    (hall β hi).diverge (div_pos (reward_pos 192) (by norm_num)) (mul_pos (by norm_num) soft_pos)
      (explicit.2.1.le.trans (by norm_num))⟩⟩

end Ohmic.Phase.Clock.Dyson.Micro
