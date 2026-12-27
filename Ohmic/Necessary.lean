module

public import Ohmic.Protection

/-! Pass necessary label events to exact, unbounded Bose currents. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {b : E → V × V} {m : Matter} {c : Scheme m} {k n : ℕ}
    {F : Current E → Prop} {G : Finset V → Prop} {u : V × Bool → ℤ} {C : ℝ}

def forced (b : E → V × V) (F : Current E → Prop) (G : Finset V → Prop) :=
  ∀ z U, protectedEdges b z U → F z → G U

def estimate (G : Finset V → Prop) (C : ℝ) :=
  ∀ w : Finset V → ℝ, (∀ U, 0 ≤ w U) → Odds.high w rarity → eventSum w G ≤ C * ∑ U, w U

theorem force_finite (hc : c.works rarity) (ht : c.Fine k n)
    (hw : Wires (corners b) (flowCharge b))
    (hF : ∀ z, F z → balance (flowCharge b) z + u = 0)
    (hG : forced b F G) (he : estimate G C) :
    finiteSum (corners b) (flowCharge b) m n (fun z => bit (F z)) ≤
      C * mean (m.angle (corners b) (flowCharge b) n (species (flowCharge b) k true)
        (species (flowCharge b) k false)) := by
  obtain ⟨S,hS⟩ := ht.fixed.mask
  let ξ := species (flowCharge b) k true
  let ζ := species (flowCharge b) k false
  have h := ht.controls hw hS ξ ζ (plain_exponent k)
  have hb := he _ (law_nn h) (law_odds h hc.1)
  rw [projectedLaw_sum _ _ _ _ h.εpos] at hb
  rw [finite_hidden m n (c.rule k) S,m.angle_hidden _ _ (c.rule k) S]
  refine le_trans (law_bound h (harmonic k u)
    (fun y => F (flows ((c.rule k).reveal S ∘ y))) G ?_ ?_) hb
  · intro y hy
    unfold ξ ζ
    rw [hidden_total,harmonic_mul,hF _ hy]
    exact AddChar.ext _ _ fun x => by simp [harmonic_apply,AddChar.map_zero_eq_one,one_apply]
  intro U y hy
  exact hG _ _ (shielded ht.ready.valid hy)

theorem force_mass (hc : c.works rarity) (hw : Wires (corners b) (flowCharge b))
    (hF : ∀ z, F z → balance (flowCharge b) z + u = 0)
    (hG : forced b F G) (he : estimate G C) :
    thermal (corners b) (flowCharge b) m (fun z => bit (F z)) ≤ C * Z (corners b) (flowCharge b) m := by
  have hp := p_weight (corners b) (flowCharge b) hc.proper
  have hn := plain_expansion (corners b) (flowCharge b) hc.proper
  refine ge_of_tendsto ((choose_closed hp hn).const_mul C) ?_
  filter_upwards [hc.2.2] with k hk
  have ht := angle_converges (corners b) (flowCharge b) hc.proper
    (species (flowCharge b) k true) (species (flowCharge b) k false)
  refine le_of_tendsto_of_tendsto
    (clock_limit _ _ hc.proper (observable.mask F)) ((linear_tendsto ht (averaging _)).const_mul C) ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hk] with n hh
  exact force_finite hc hh hw hF hG he

end Clock.Dyson

end Phase
end Ohmic
