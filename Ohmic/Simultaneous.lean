module

public import Ohmic.Star

/-! An explicit joint bound at any prescribed rate, with no small single-site mean square. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {H : E → Finset V} {ρ : E → Ω → ℝ}
    {P F : V → (E → Ω) → ℝ} {M δ r : ℝ} {S : Finset V}

/-- Costs valid irrespective of the set of tested sites. -/
def tiny (M r : ℝ) := (r ^ 49 / M ^ (7*49)) ^ 2 / (4 * M)

theorem tiny_pos (hm : 1 ≤ M) (hr : 0 < r) : 0 < tiny M r := by
  have : 0 < M := by linarith
  unfold tiny
  positivity

theorem simultaneous (hc : ∀ e, (H e).card = 2) (ht : NoTriangle H)
    (hz : ∀ i, (Thin.incident H i).card ≤ 6) (hρ : ∀ e y, 0 ≤ ρ e y)
    (hn : ∀ i x, 0 ≤ F i x) (hfp : ∀ i x, F i x ≤ P i x) (hp : ∀ i x, P i x ≤ 1)
    (hf : ∀ i, Uses (Thin.incident H i) (F i))
    (hr : 0 < r) (hu : r ≤ 1) (hm : 1 ≤ M) (hδ : 0 ≤ δ) (hs : δ ≤ tiny M r)
    (h₀ : ∀ i, i ∉ halo H S → mean (fun x => dens ρ (Thin.incident H i) x * F i x ^ 2) ≤ 1)
    (h₁ : ∀ i, mean (fun x => dens ρ (Thin.incident H i) x * P i x) ≤ M)
    (hl : ∀ v ∈ S, mean (patch H ρ P v) ≤ M)
    (bad : V → (E → Ω) → Prop)
    (hgood : ∀ v ∈ S, ∀ x, smooth (Thin.incident H v)
      (fun y => dens ρ (Thin.incident H v) y * F v y * bit (¬bad v y)) x ≤ δ)
    (hbad : ∀ v ∈ S, mean (fun y => patch H ρ P v y * bit (bad v y)) ≤ δ) :
    mean (fun x => dens ρ univ x * ∏ i, F i x) ≤ r^S.card := by
  have hM : 0 < M := by linarith
  have he (x : E → Ω) : dens ρ univ x * ∏ i, F i x = ∏ i, dress H ρ F i x := by
    simp only [dress,prod_mul_distrib,show ∀ s, Real.sqrt (dens ρ s x) =
      ∏ e ∈ s, Real.sqrt (ρ e (x e)) from fun s => Real.sqrt_prod _ (fun e _ => hρ e _),
      distribute_all hc,Real.sq_sqrt (hρ _ _)]
    rfl
  simp only [he]
  refine joint (S:=S) (fun e => (hc e).le) hz (dress_uses hf)
    (fun i y => mul_nonneg (Real.sqrt_nonneg _) (hn i y))
    (a:=r^49 / M^(7*49)) hm (by positivity) hr hu
    (div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')).le ?_
    (fun i => ordinary_bound hρ hn hfp hp hm i (h₁ i)) ?_
  · intro i hi
    apply le_of_sq_le_sq _ zero_le_one
    simp only [rms_sq,dress_sq hρ,one_pow]
    exact h₀ i hi
  intro i hi
  have hs' := (le_div_iff₀ (show 0 < 4*M by positivity)).mp hs
  rw [mul_comm] at hs'
  refine le_of_sq_le_sq (le_trans ?_ hs') (by positivity)
  exact star_bound hc ht hρ hn hfp hp hM.le hδ i (hf i)
    ((mean_mono fun x => mul_le_mul_of_nonneg_left (hfp i x) (dens_nn hρ _ _)).trans (h₁ i))
    (hl i hi) (bad i) (hgood i hi) (hbad i hi)

end Tensor

end Phase
end Ohmic
