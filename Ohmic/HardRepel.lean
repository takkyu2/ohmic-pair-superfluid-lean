module

public import Ohmic.HardSeparate

/-! The sharp zero-contact side of the second-order comparison for balanced fillings up to one half. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}
variable {L k : ℕ} {p t u ε δ w d : ℝ}

variable [NeZero L]

theorem high_cost (hL : 4 ≤ L) (he : Even L) (hk : 2*k ≤ L^2) (hu : 8 ≤ u) :
    (model (square L) (equal k)).effectiveEdge u = -8*k := by
  have h3 : 3 ≤ L := by omega
  have h := square_regular h3
  have hg : Graph (square L) := ⟨h.bin,h.sym,h.diag⟩
  obtain ⟨x,hx⟩ := separated_bits he hk
  have : Nonempty (Basis (Square L) (equal k)) := ⟨x⟩
  have hu' : 0 ≤ u := by linarith
  apply le_antisymm
  · have hm := effective_le (graph_reg hg _) hu' (point x)
    have hn : scalarNorm (point x) = 1 := by simp [scalarNorm,point,ite_pow]
    have hd : (model (square L) (equal k)).scalarCost (point x) = 0 := by
      simp [scalarCost,model,point,ite_pow,mul_ite,color_zero he hx]
    rw [effective,hd,color_hop he h3 hx,hn] at hm
    linarith only [hm]
  apply edge_ge
  intro f
  have hm := effective_le (graph_reg hg _) (by norm_num : (0:ℝ) ≤ 8) f
  have hs := mul_le_mul_of_nonneg_right (row_eight (k:=k) h) (scalarNorm_nn f)
  rw [effective] at hm ⊢
  linarith only [hm,hs,mul_le_mul_of_nonneg_right hu (scalar_nonneg (graph_reg hg _) f)]

theorem contact_zero (hp : 1 < p) (hu : 8 < u) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      ∀ k : ℕ, 0 < k → 2*k ≤ L^2 →
      ∀ v : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) t u δ v →
          0 ≤ fraction (square L) v ∧ fraction (square L) v < ε := by
  have hu' : 0 ≤ u := by linarith
  have hz := sub_pos.mpr hu
  let δ := (u-8)*ε/8
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,particle_uniform hp hu' hδ,
    particle_uniform hp (by norm_num : (0:ℝ) ≤ 8) hδ] with t ht ha hb L _ hL he k hk hv v hn
  have h3 : 3 ≤ L := by omega
  have g := square_regular h3
  have hg : Graph (square L) := ⟨g.bin,g.sym,g.diag⟩
  have hs : Slope (square L) k u 8 0 := by
    rw [Slope,high_cost hL he hv hu.le,high_cost hL he hv le_rfl]
    simp
  have hm : k ≤ L^2 := by omega
  have hx := particle_slope hg hp (mem_Ioi.mp ht) (by norm_num : (0:ℝ) ≤ 8)
    hk (ha L h3 _ (fun _ => hm)) (hb L h3 _ (fun _ => hm)) hs hn
  refine ⟨div_nonneg ((graph_reg hg _).penalty_nn v) (mul_nonneg (Nat.cast_nonneg _) hn.1.le),?_⟩
  apply lt_of_mul_lt_mul_left _ hz.le
  unfold δ at hδ hx
  linarith only [hx,hδ]

end Ohmic.Fock.Hard
