module

public import Ohmic.FormWindow
public import Ohmic.HardRepel

/-! Uniform contact intervals in the closed hard-core canonical sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Hard

variable {p u t ε δ : ℝ}

theorem quarter_window (hp : 1 < p) (hu : 0 ≤ u) (hw : u < 4) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      contactWindow (model (square L) (equal (quarter L))) p s (u*A p s)
        (A p s*d*Fintype.card (Square L)) (quarter L) ((4-u)/(8-u)-ε) 1 := by
  obtain ⟨d,hd,hh⟩ := quarter_lower hp hu hw he
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with s hs L _ hL hE
  refine extend_bounds (Nat.cast_pos.mpr (quarter_positive hL hE)) fun v hv h => ?_
  have g := hs L hL hE v ⟨hv,h⟩
  exact ⟨g.1.le,g.2⟩

theorem saturated_window (hp : 1 < p) (hu : 0 ≤ u) (hw : u < Real.sqrt 10 - 3) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 →
      contactWindow (model (square L) (equal k)) p s (u*A p s)
        (A p s*d*pop (equal k)) k (1-ε) 1 := by
  obtain ⟨d,hd,hh⟩ := all_saturation hp hu hw he
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with s hs L _ hL hE k hk hv
  refine extend_bounds (Nat.cast_pos.mpr hk) fun v hn h => ?_
  have g := hs L hL hE k hk hv v ⟨hn,h⟩
  exact ⟨g.1.le,g.2⟩

theorem density_window (hp : 1 < p) (hu : 0 ≤ u) (hw : u < 8) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 →
      contactWindow (model (square L) (equal k)) p s (u*A p s)
        (A p s*d*pop (equal k)) k (flatFraction L k u-ε) 1 := by
  obtain ⟨d,hd,hh⟩ := density_contact hp hu hw he
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with s hs L _ hL k hk hv
  refine extend_bounds (Nat.cast_pos.mpr hk) fun v hn h => ?_
  have g := hs L hL k hk hv v ⟨hn,h⟩
  exact ⟨g.1.le,g.2⟩

theorem repulsive_window (hp : 1 < p) (hw : 8 < u) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      ∀ k : ℕ, 0 < k → 2*k ≤ L^2 →
      contactWindow (model (square L) (equal k)) p s (u*A p s)
        (A p s*d*pop (equal k)) k 0 ε := by
  obtain ⟨d,hd,hh⟩ := contact_zero hp hw he
  refine ⟨d,hd,?_⟩
  filter_upwards [hh] with s hs L _ hL hE k hk hv
  refine extend_bounds (Nat.cast_pos.mpr hk) fun v hn h => ?_
  have g := hs L hL hE k hk hv v ⟨hn,h⟩
  exact ⟨g.1,g.2.le⟩

end Ohmic.Fock.Friedrichs
