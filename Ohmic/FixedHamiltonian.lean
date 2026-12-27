module

public import Ohmic.Scalars
public import Ohmic.Temperature
public import Ohmic.HeatMix

/-! The inverse temperature varies at fixed hopping, bare potential, cutoff and spectral density. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory

def unscaled (m : Matter) (β : ℝ) : Prop :=
  (m.atBeta β).hopping = β*m.hopping ∧ (m.atBeta β).alpha = m.alpha ∧
  (∀ i j, (m.atBeta β).d.shape i j = β*m.d.shape i j ∧
    bareSite (m.atBeta β) i j = β*bareSite m i j) ∧
  ∀ (k : ℕ) (u : Fin k → ℝ) (N : Counts k),
    action (m.atBeta β) u N = β/2 *
      ∫ p, (difference N (older u p.1) - difference N (older u p.2))^2
        ∂Bath.mix β (Bath.ohmic m.alpha m.w)

theorem unscaled_of {m : Matter} {β : ℝ} (hw : 0 < m.w) (hβ : 0 < β) :
    unscaled m β := by
  obtain ⟨hj,ha,_,hs⟩ := m.beta_parameters hβ
  refine ⟨hj,ha,fun i j => ⟨hs i j,?_⟩,fun k u N => ?_⟩
  · rw [bareSite,bareSite,hs,ha,show (m.atBeta β).w = β*m.w from rfl]
    ring
  · have ht : 0 ≤ m.alpha := by unfold Matter.alpha; positivity
    have h := prefixBM u (difference N)
    have hb : BM (fun p : ℝ × ℝ => (difference N (older u p.1) -
        difference N (older u p.2))^2) :=
      ((h.comp measurable_fst).sub (h.comp measurable_snd)).pow 2
    rw [action,ha,show (m.atBeta β).w = β*m.w from rfl,scaled_mix hβ ht hw hb]
    ring

/-- One fixed bare Hamiltonian for each U. The same interval and bounds apply to every box. -/
theorem fixed_temperature :
    ∃ (m : Matter) (B a η r b C : ℝ), 1 < B ∧ 0 < m.d.U ∧ 0 < a ∧ 0 < η ∧ 0 < r ∧
      0 < b ∧ 0 < C ∧ ∀ U : ℝ, 0 < U → U ≤ m.d.U →
        microscopic (m.withU U) ∧ ∀ β ∈ Set.Icc 1 B,
          unscaled (m.withU U) β ∧ phase ((m.withU U).atBeta β) a η r b C := by
  obtain ⟨m,B,a,η,r,b,C,hB,hU,ha,hη,hr,hb,hC,h⟩ := cold
  refine ⟨m,B,a,η,r,b,C,hB,hU,ha,hη,hr,hb,hC,fun U hu hv => ?_⟩
  have he (p : Matter) : p.atBeta 1 = p := by simp [Matter.atBeta,Well.scale]
  have hp := (h 1 ⟨le_rfl,hB.le⟩ U hu hv).1
  rw [he] at hp
  exact ⟨hp,fun β hβ => ⟨unscaled_of hp.1.1.low (zero_lt_one.trans_le hβ.1),h β hβ U hu hv⟩⟩

end Micro

end Clock.Dyson

end Phase
end Ohmic
