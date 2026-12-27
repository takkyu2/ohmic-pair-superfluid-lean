module

public import Ohmic.Counterflow
public import Ohmic.PlanarPair
public import Ohmic.Planes
public import Ohmic.Peierls

/-! Lowering the positive static cost leaves all the numerical comparison estimates valid. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

def Matter.withU (m : Matter) (U : ℝ) : Matter := { m with d := {m.d with U := U} }

variable {m : Matter} {U q : ℝ}

theorem Well.Window.weaken {d : Well} {D : ℕ} {v η : ℝ}
    (h : d.Window D v η) (hu : 0 < U) (hle : U ≤ d.U) :
    ({d with U := U} : Well).Window D v η := by
  have h' := mul_le_mul_of_nonneg_right hle (sq_nonneg (d.ν:ℝ))
  obtain ⟨H,hH,hν,hx⟩ := h.enough
  refine ⟨⟨h.proper.room,h.proper.warm,hu,h'.trans_lt h.proper.small⟩,
    h.vpos,h.vle,H,hH,hν,hx.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h')) (sq_nonneg _))
    (sq_nonneg _)

def Scheme.withU (c : Scheme m) (U : ℝ) : Scheme (m.withU U) :=
  ⟨c.s,c.N,c.K,c.a,c.f,c.v,c.L,c.u,c.T,c.r,c.η,c.θ,c.ε,c.W⟩

theorem Scheme.works.weaken {c : Scheme m} (h : c.works q)
    (hu : 0 < U) (hle : U ≤ m.d.U) : (c.withU U).works q := by
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2] with k hk
  filter_upwards [hk] with t ht
  have hf := ht.fixed
  exact ⟨⟨hf.room,hf.cutoff,hf.weight.weaken hu hle,hf.prices,hf.cover,hf.power,hf.small,hf.tiny,hf.gap,
    hf.odds⟩,ht.time,ht.ready⟩

namespace Dyson

theorem Budget.weaken {c : Scheme m} {ρ r : ℝ} (h : Budget c ρ r) (U : ℝ) :
    Budget (c.withU U) ρ r :=
  ⟨h.allow,h.positive,h.small,h.cost_le⟩

theorem roof_weaken (c : Scheme m) (U ρ r : ℝ) : roof (c.withU U) ρ r = roof c ρ r := rfl

end Dyson

end Clock

end Phase
end Ohmic
