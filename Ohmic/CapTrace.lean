module

public import Ohmic.FixedHamiltonian
public import Ohmic.LevelBath
public import Ohmic.Bath

/-! The driven oscillator trace on every local history of the grand canonical expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Micro

open Classical

open QXY QXY.Ray QXY.Dipole

def modesAt (p : Matter) (β : ℝ) : Prop :=
  ∀ (k : ℕ) (u : Fin k → ℝ) (N : Counts k),
    let D := fun s => difference N (older u s)
    (∃ A, Level.modes β D A) ∧ ∀ A, Level.modes β D A →
      Integrable (Level.logRatio β A) (Bath.ohmic p.alpha p.w) ∧
      (∫ ω, Level.logRatio β A ω ∂Bath.ohmic p.alpha p.w) = -action (p.atBeta β) u N

theorem modesAt_of {p : Matter} {β : ℝ} (hw : 0 < p.w) (hβ : 0 < β) : modesAt p β := by
  have hα : 0 ≤ p.alpha := by unfold Matter.alpha; positivity
  let _ := Bath.ohmicFinite hα hw
  intro k u N
  have h := Level.continuum hβ (prefixBM u (difference N))
    (Bath.ohmic p.alpha p.w) (Level.positive_ohmic _ _)
  refine ⟨h.1,fun A hA => ⟨(h.2 A hA).1,?_⟩⟩
  rw [(h.2 A hA).2,(unscaled_of hw hβ).2.2.2 k u N,neg_mul]

end Ohmic.Phase.Clock.Dyson.Micro
