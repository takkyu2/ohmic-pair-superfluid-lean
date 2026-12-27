module

public import Ohmic.HardTotal

/-! Exclusion of defect sectors below the explicit variational threshold. The system need not be at quarter filling. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {L k : ℕ} {p u ε : ℝ}

theorem pure_limit (hg : Graph J) (hu : 0 ≤ u) (f : Basis V (equal k) → ℝ) (hf : Pure f) :
    score J f ≤ (u*k-(model J (equal k)).effectiveEdge u)*scalarNorm f := by
  have hh := effective_le (graph_reg hg _) hu f
  rw [effective,hf.cost,pure_score hg hf] at hh
  change _ ≤ u*((k:ℝ)*scalarNorm f) - _ at hh
  linarith

theorem mixed_limit [NeZero L] (hL : 4 ≤ L) (he : Even L) (hu : 0 ≤ u)
    {r : Square L → ℝ} (f : Basis (Square L) (equal k) → ℝ)
    (hf : ∀ x, f x ≠ 0 → spin x = r) (hn : ∀ x, 0 ≤ f x) (hp : 0 < scalarNorm f) :
    (model (square L) (equal k)).scalarHop f +
      threshold*((k:ℝ)*scalarNorm f-(model (square L) (equal k)).scalarCost f) ≤
      (u*k-(model (square L) (equal k)).effectiveEdge u)*scalarNorm f := by
  have h := square_regular (L:=L) (by omega)
  have hg : Graph (square L) := ⟨h.bin,h.sym,h.diag⟩
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hh
    simp [scalarNorm,hh] at hp
  obtain ⟨y,hy,hq,h0⟩ := sign_choice hg x
  rw [hf x hx] at hy hq
  have hr : Recolor r y f := ⟨hn,hf,hy⟩
  have hm (s) := averaged hL he (singles y) (pure_limit hg hu) _
    (hr.pure s) (hr.pinned s)
  simp only [hr.norm] at hm
  linarith only [hm true,hm false,hr.gain_sum h h0,hr.score_sum hg hq]

theorem defect_bound [NeZero L] (hL : 4 ≤ L) (he : Even L) (hu : 0 ≤ u)
    (f : Basis (Square L) (equal k) → ℝ) :
    ((model (square L) (equal k)).effectiveEdge u + (threshold-u)*k)*scalarNorm f ≤
      (model (square L) (equal k)).effective threshold f := by
  have h := square_regular (L:=L) (by omega)
  have hg : Graph (square L) := ⟨h.bin,h.sym,h.diag⟩
  apply promote (graph_reg hg _)
  intro r g hr hn hp
  rw [effective]
  linarith only [mixed_limit hL he hu (r:=r) g hr hn hp]

theorem exact_slope [NeZero L] (hL : 4 ≤ L) (he : Even L) (hu : 0 ≤ u)
    (hk : k ≤ Fintype.card (Square L)) :
    Slope (square L) k u threshold 1 := by
  have : Nonempty (Basis (Square L) (equal k)) := exists_basis (fun _ => hk)
  have hh := edge_ge (n:=equal k) (defect_bound hL he hu)
  unfold Slope
  linarith only [hh]

theorem quarter_saturation (hp : 1 < p) (hu : 0 ≤ u) (hw : u < Real.sqrt 10 - 3)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ContactBound p t u δ (1-ε) := by
  apply transfer (w:=threshold) hp hu hw hε
  intro L _ hL he
  exact exact_slope hL he hu (by rw [sized he]; omega)

end Ohmic.Fock.Hard
