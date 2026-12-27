module

public import Ohmic.LevelBath
public import Ohmic.MirrorCovariance

/-! Oscillator derivation of the common and differential weights on the actual occupation histories. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {V : Type} {M : ℕ}

def charge (c : Bool) (x y : Line V M) (j : V) (s : ℝ) :=
  occ x j s + (if c then (1:ℝ) else -1) * occ y j s

variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem sites (c : Bool) (x y : Line V M) {β : ℝ} (hb : 0 < β) (u : ℝ)
    (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)] (hp : ∀ j, ∀ᵐ ω ∂ρ j, 0 < ω) :
    (∃ A : V → ℝ → ℝ → ℕ → ℕ → ℝ, ∀ j, modes β (charge c x y j) (A j)) ∧
    ∀ A : V → ℝ → ℝ → ℕ → ℕ → ℝ, (∀ j, modes β (charge c x y j) (A j)) →
      (∀ j, Integrable (logRatio β (A j)) (ρ j)) ∧
      influence c β u ρ (x,y) = exp (-(β*u) * overlap x y +
        ∑ j, ∫ ω, logRatio β (A j) ω ∂ρ j) := by
  have hr (j : V) : BM (charge c x y j) := Mirror.charge_bm c x y j
  have hc (j : V) := continuum hb (hr j) (ρ j) (hp j)
  constructor
  · choose A hA using fun j => (hc j).1
    exact ⟨A,hA⟩
  intro A hA
  refine ⟨fun j => ((hc j).2 _ (hA j)).1,?_⟩
  let d := if c then (1:ℝ) else -1
  have hs := signalBM (V := V) (M := M)
  have hf := ((hs.sect x).add ((BM.const d).mul (hs.sect y))).pow 2
  rw [influence,bathIntegral β ρ hf hb.le,sub_eq_add_neg,← neg_mul (β/2),Finset.mul_sum]
  apply congrArg Real.exp
  apply congrArg (fun v => -(β*u) * overlap x y + v)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [((hc j).2 _ (hA j)).2]
  apply congrArg (fun v => -(β/2)*v)
  refine integral_congr_ae ?_
  filter_upwards [ae_pair β (ρ j)] with p h
  simp only [signal,h.1.le,ite_true,charge,d]
  ring

end Ohmic.Level
