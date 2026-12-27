module

public import Ohmic.OrderLaws

/-! The same one-well Hamiltonian parameters, including an interval of static repulsion, in both dimensions. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open QXY.Dipole

variable {m : Matter} {c : Scheme m} {ρ r : ℝ}

theorem order_at (hc : c.works rarity) (hb : Budget c ρ r)
    (hu : m.d.U < 4*m.alpha*m.w) :
    ordered m (reward 192/4) (384*softness) r floorTwist (roof c ρ r) := by
  have hm := hc.proper
  obtain ⟨hh,ha,he,_⟩ := m.physical_parameters hm
  refine ⟨⟨hm,hh,ha,he,hu,fun _ _ h => hm.well.curvature h,m.d.increment,hm.well.bottom⟩,
    fun n x y h => ⟨square_pair hc hb x y h,fun s =>
      ⟨single_nonneg _ _ hm _ _,decay2 hc s x y⟩⟩,
    fun n x y _ => ⟨solid_order hc x y,fun s =>
      ⟨single_nonneg _ _ hm _ _,decay3 hc s x y⟩⟩,
    plane_mean hc hb,fun _ => solid_mean hc,?_,?_,counter2 hc hb,counter3 hc hb⟩
  · intro n i
    refine ⟨twist_law _ _ hm _ _,⟨common2 hc n i,upper2 hc hb n true i⟩,
      ⟨stiffness_nn _ _ hm _ _ _,reverse2 hc hb n i⟩,upper2 hc hb n false i,
      ⟨expect_nonneg _ _ hm (fun _ => bit_nn _),?_⟩⟩
    rw [relative_eq]
    simpa only [rateBox,size_plane,Nat.cast_pow] using rare2 hc n i
  intro n i
  refine ⟨twist_law _ _ hm _ _,⟨common3 hc n i,upper3 hc hb n true i⟩,
    ⟨stiffness_nn _ _ hm _ _ _,reverse3 hc hb n i⟩,upper3 hc hb n false i,
    ⟨expect_nonneg _ _ hm (fun _ => bit_nn _),?_⟩⟩
  rw [relative_eq]
  simpa only [rateBox,size3,Nat.cast_pow] using rare3 hc n i

theorem replace_cost (m : Matter) (v u : ℝ) : (m.withU v).withU u = m.withU u := rfl

theorem superfluid :
    ∃ (m : Matter) (a η r b C : ℝ), 0 < m.d.U ∧ 0 < a ∧ 0 < η ∧ 0 < r ∧ 0 < b ∧
      0 < C ∧ ∀ U : ℝ, 0 < U → U ≤ m.d.U → ordered (m.withU U) a η r b C := by
  obtain ⟨m,c,hc⟩ := Scheme.choose_scheme (q:=rarity) (by norm_num [rarity])
  obtain ⟨ρ,r,hb⟩ := make_budget hc
  have hα := (m.physical_parameters hc.proper).2.1
  have hw := hc.proper.low
  have hr := hb.positive
  have he : 0 < 2*m.alpha*m.w := by positivity
  let B := min m.d.U (2*m.alpha*m.w)
  refine ⟨m.withU B,reward 192/4,384*softness,r,floorTwist,roof c ρ r,
    lt_min hc.proper.well.repels he,div_pos (reward_pos 192) (by norm_num),
    mul_pos (by norm_num) soft_pos,hr,floorTwist_pos,by unfold roof; positivity,?_⟩
  intro U hu hle
  change U ≤ B at hle
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hle
  have ht : U < 4*m.alpha*m.w := by linarith only [he,h₂]
  rw [replace_cost]
  have hh := order_at (hc.weaken hu h₁) (hb.weaken U) ht
  rw [roof_weaken] at hh
  exact hh

end Clock.Dyson

end Phase
end Ohmic
