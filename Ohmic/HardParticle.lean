module

public import Ohmic.HardSaturation

/-! Uniform approximation and contact transfer per particle, down to a single pair. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}
variable {L k : ℕ} {p t u ε δ w d : ℝ}

/-- This also gives fixed-particle convergence, even when the density goes to zero. -/
theorem particle_uniform (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (n : Bool → ℕ),
      (∀ s, n s ≤ L^2) → PerParticle (square L) n p t u ε := by
  filter_upwards [per_particle hp hu he] with t h L _ hL n hn
  have : Nonempty (Basis (Square L) n) := exists_basis (by
    simpa only [Square,Fintype.card_prod,ZMod.card,sq] using hn)
  exact h L hL n

variable [MeasurableSpace V] [MeasurableSingletonClass V]

def NearParticle (J : V → V → ℝ) (t u δ : ℝ) (v : Basis V n → Packet V p) :=
  0 < size v ∧ (model J n).energy t (u*A p t) v ≤
    ((model J n).bottom p t (u*A p t) + A p t*δ*pop n) * size v

theorem particle_exists [NeZero L] (hk : 0 < k) (hv : k ≤ L^2)
    (hp : 1 < p) (ht : 0 < t) (u : ℝ) (hd : 0 < δ) :
    ∃ v : Basis (Square L) (equal k) → Packet (Square L) p,
      NearParticle (square L) t u δ v := by
  have : Nonempty (Basis (Square L) (equal k)) := exists_basis (by
    intro s; simpa only [equal,Square,Fintype.card_prod,ZMod.card,sq] using hv)
  let T := model (square L) (equal k)
  let E := T.bottom p t (u*A p t)
  have hm : E < E + A p t*δ*pop (equal k) :=
    lt_add_of_pos_right _ (mul_pos (mul_pos (A_pos hp ht) hd)
      (by unfold pop equal; positivity))
  by_contra hn
  apply hm.not_ge
  apply le_csInf (T.quotients_inhabited ..)
  rintro _ ⟨v,hv,rfl⟩
  rw [le_div_iff₀ hv]
  by_contra! he
  exact hn ⟨v,hv,he.le⟩

theorem particle_slope (hg : Graph J) (hp : 1 < p) (ht : 0 < t)
    (hw : 0 ≤ w) (hk : 0 < k)
    (ha : PerParticle J (equal k) p t u δ) (hb : PerParticle J (equal k) p t w δ)
    (h : Slope J k u w d) {v : Basis V (equal k) → Packet V p}
    (hv : NearParticle J t u δ v) :
    (w-u)*d - 6*δ ≤ (w-u) * fraction J v := by
  have hA := A_pos hp ht
  have hz := (model J (equal k)).bottom_le
    ((graph_reg hg _).bounded p ht.le (mul_nonneg hw hA.le)) hv.1
  have hx := hv.2
  have hy := (abs_le.mp ha).2
  have hc := (abs_le.mp hb).1
  simp only [pop,equal] at hy hc hx
  rw [energy] at hz hx
  unfold Slope at h
  have hn := hv.1
  rw [fraction,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hA
  linarith only [hx,hz,mul_le_mul_of_nonneg_right hy hn.le,mul_le_mul_of_nonneg_right hc hn.le,
    mul_le_mul_of_nonneg_left h (mul_nonneg hA.le hn.le)]

theorem particle_contact (hp : 1 < p) (hu : 0 ≤ u) (hw : u < w) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 → ∀ d, Slope (square L) k u w d →
      ∀ v : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) t u δ v →
          d-ε < fraction (square L) v ∧ fraction (square L) v ≤ 1 := by
  have hs := sub_pos.mpr hw
  let δ := (w-u)*ε/8
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,particle_uniform hp hu hδ,
    particle_uniform hp (hu.trans hw.le) hδ] with t ht ha hb L _ hL k hk hv d h v hn
  have g := square_regular hL
  have hx := particle_slope ⟨g.bin,g.sym,g.diag⟩ hp (mem_Ioi.mp ht)
    (hu.trans hw.le) hk (ha L hL _ (fun _ => hv)) (hb L hL _ (fun _ => hv)) h hn
  refine ⟨?_,fraction_le hk hn.1⟩
  apply lt_of_mul_lt_mul_left _ hs.le
  unfold δ at hδ hx
  linarith only [hx,hδ]

end Ohmic.Fock.Hard
