module

public import Ohmic.HardParticle

/-! Contact bounds with arbitrary dilution and no lower density cutoff. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}
variable {L k : ℕ} {p t u ε δ w d : ℝ}

theorem all_saturation (hp : 1 < p) (hu : 0 ≤ u) (hw : u < Real.sqrt 10 - 3)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 →
      ∀ v : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) t u δ v →
          1-ε < fraction (square L) v ∧ fraction (square L) v ≤ 1 := by
  obtain ⟨δ,hδ,hh⟩ := particle_contact hp hu (show u < threshold from hw) he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with t h L _ hL he' k hk hv
  have hm : k ≤ Fintype.card (Square L) := by simpa [Square,ZMod.card,sq] using hv
  exact h L (by omega) k hk hv 1 (exact_slope hL he' hu hm)

theorem flat_density (h : Lattice J 4) (hv : k ≤ Fintype.card V)
    (hV : 1 < (Fintype.card V:ℝ)) (hu : 0 ≤ u) :
    (model J (equal k)).effectiveEdge u ≤
      (u - 16*((Fintype.card V:ℝ)-k)/(Fintype.card V-1))*k := by
  have hg : Graph J := ⟨h.bin,h.sym,h.diag⟩
  let f : Basis V (equal k) → ℝ := flat
  have hf : 0 < scalarNorm f := flat_pos hv
  have hm := effective_le (graph_reg hg (equal k)) hu f
  have he := flat_value (equal k) h
  simp only [equal] at he
  have hc : (model J (equal k)).scalarCost f = (k:ℝ)*scalarNorm f :=
    flat_pure.cost J
  rw [effective,hc] at hm
  apply le_of_mul_le_mul_right _ hf
  rw [sub_mul,sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  have hs : 0 < (Fintype.card V:ℝ)-1 := sub_pos.mpr hV
  apply le_of_mul_le_mul_right _ hs
  rw [sub_mul,div_mul_cancel₀ _ hs.ne']
  linarith only [he,mul_le_mul_of_nonneg_right hm hs.le]

def flatFraction (L k : ℕ) (u : ℝ) :=
  1 - 16*((k:ℝ)-1)/(((L:ℝ)^2-1)*(8-u))

theorem density_slope [NeZero L] (hL : 3 ≤ L) (hk : k ≤ L^2)
    (hu : 0 ≤ u) (hw : u < 8) : Slope (square L) k u 8 (flatFraction L k u) := by
  have h := square_regular hL
  have hv : (Fintype.card (Square L):ℝ) = (L:ℝ)^2 := by simp [Square,sq,ZMod.card]
  have hL' : (3:ℝ) ≤ L := by exact_mod_cast hL
  have hV : 1 < (L:ℝ)^2 := by nlinarith
  have hm : k ≤ Fintype.card (Square L) := by simpa [Square,ZMod.card,sq] using hk
  have : Nonempty (Basis (Square L) (equal k)) := exists_basis (fun _ => hm)
  have hf := flat_density h hm (by rw [hv]; exact hV) hu
  rw [hv] at hf
  have hs : 0 < (L:ℝ)^2-1 := sub_pos.mpr hV
  have hz : 0 < 8-u := sub_pos.mpr hw
  have he : (8-u)*flatFraction L k u =
      -8 - (u-16*((L:ℝ)^2-k)/((L:ℝ)^2-1)) := by
    rw [flatFraction]
    field_simp
    ring
  rw [Slope,he]
  linarith only [hf,row_eight (k:=k) h]

theorem density_contact (hp : 1 < p) (hu : 0 ≤ u) (hw : u < 8) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 →
      ∀ v : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) t u δ v →
          flatFraction L k u-ε < fraction (square L) v ∧ fraction (square L) v ≤ 1 := by
  obtain ⟨δ,hδ,hh⟩ := particle_contact hp hu hw he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with t h L _ hL k hk hv
  exact h L hL k hk hv _ (density_slope hL hv hu hw)

end Ohmic.Fock.Hard
