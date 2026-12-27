module

public import Ohmic.Splitting

/-! Explicit local requirements for the simultaneous estimate on the lattice. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {H : E → Finset V} {ρ : E → Ω → ℝ}
    {P F : V → (E → Ω) → ℝ} {M δ : ℝ}

def patch (H : E → Finset V) (ρ : E → Ω → ℝ) (P : V → (E → Ω) → ℝ)
    (v : V) (x : E → Ω) :=
  dens ρ (touching H (ball H v)) x * ∏ i ∈ ball H v, P i x

omit [Fintype Ω] [Nonempty Ω] in
theorem exact_star (hc : ∀ e, (H e).card = 2) (ht : NoTriangle H)
    (hρ : ∀ e y, 0 ≤ ρ e y) (F : V → (E → Ω) → ℝ) (v : V) (x : E → Ω) :
    (∏ i ∈ ball H v, dress H ρ F i x) =
      Real.sqrt (dens ρ (border H v) x) *
        (dens ρ (Thin.incident H v) x * F v x * ∏ i ∈ (ball H v).erase v, F i x) := by
  simp only [dress,prod_mul_distrib,star_scale hc ht hρ]
  rw [← mul_prod_erase _ (fun i => F i x) (in_ball H v)]
  ring

omit [Fintype Ω] [Nonempty Ω] in
theorem star_control (hρ : ∀ e y, 0 ≤ ρ e y)
    (hn : ∀ i x, 0 ≤ F i x) (hfp : ∀ i x, F i x ≤ P i x)
    (hp : ∀ i x, P i x ≤ 1) (v : V) (x : E → Ω) :
    Real.sqrt (dens ρ (border H v) x) ^ 2 *
      (dens ρ (Thin.incident H v) x * F v x * (∏ i ∈ (ball H v).erase v, F i x) ^ 2) ≤
        patch H ρ P v x := by
  rw [Real.sq_sqrt (dens_nn hρ _ _),patch,← border_cover,← mul_prod_erase _ _
    (in_ball H v),mul_assoc (dens ρ (border H v) x),
    ← mul_assoc (dens ρ (Thin.incident H v) x),← Finset.prod_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (hfp v x) (dens_nn hρ _ _))
    (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => ?_))
    (prod_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (dens_nn hρ _ _) ((hn v x).trans (hfp v x)))) (dens_nn hρ _ _)
  exact (pow_le_of_le_one (hn i x) ((hfp i x).trans (hp i x)) (by decide : 2 ≠ 0)).trans
    (hfp i x)

/-- The small typical estimate reads only the incident edge clocks.  The
exceptional estimate may use all the other edges touching the closed star. -/
theorem star_bound (hc : ∀ e, (H e).card = 2) (ht : NoTriangle H)
    (hρ : ∀ e y, 0 ≤ ρ e y) (hn : ∀ i x, 0 ≤ F i x)
    (hfp : ∀ i x, F i x ≤ P i x) (hp : ∀ i x, P i x ≤ 1)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (v : V)
    (hf : Uses (Thin.incident H v) (F v))
    (hs : mean (fun x => dens ρ (Thin.incident H v) x * F v x) ≤ M)
    (hl : mean (patch H ρ P v) ≤ M)
    (bad : (E → Ω) → Prop)
    (hgood : ∀ x, smooth (Thin.incident H v)
      (fun y => dens ρ (Thin.incident H v) y * F v y * bit (¬ bad y)) x ≤ δ)
    (hbad : mean (fun y => patch H ρ P v y * bit (bad y)) ≤ δ) :
    priceStar H (dress H ρ F) v ^ 2 ≤ 4*M*δ := by
  have he : Uses (border H v) (fun x => Real.sqrt (dens ρ (border H v) x)) :=
    fun _ _ h => congrArg Real.sqrt (dens_uses ρ _ _ _ h)
  have hu : Uses (Thin.incident H v)
      (fun x => dens ρ (Thin.incident H v) x * F v x) :=
    fun _ _ h => congrArg₂ (· * ·) (dens_uses ρ _ _ _ h) (hf _ _ h)
  simp only [priceStar,exact_star hc ht hρ]
  exact split_payment he (border_disjoint H v)
    (fun x => mul_nonneg (dens_nn hρ _ x) (hn v x)) hM hδ
    (fun x => le_trans (smooth_const hu (Subset.refl _) x).le hs)
    (star_control hρ hn hfp hp v) hl bad hgood hbad

theorem ordinary_bound (hρ : ∀ e y, 0 ≤ ρ e y) (hn : ∀ i x, 0 ≤ F i x)
    (hfp : ∀ i x, F i x ≤ P i x) (hp : ∀ i x, P i x ≤ 1) (hM : 1 ≤ M) (v : V)
    (hs : mean (fun x => dens ρ (Thin.incident H v) x * P v x) ≤ M) :
    rms (dress H ρ F v) ≤ M := by
  refine le_of_sq_le_sq ?_ (by linarith)
  simp only [rms_sq,dress_sq hρ]
  refine (mean_mono (q:=fun x => dens ρ (Thin.incident H v) x * P v x)
    (fun x => mul_le_mul_of_nonneg_left ?_ (dens_nn hρ _ _))).trans
      (hs.trans (le_self_pow₀ hM (by decide : 2 ≠ 0)))
  exact (pow_le_of_le_one (hn v x) ((hfp v x).trans (hp v x)) (by decide : 2 ≠ 0)).trans
    (hfp v x)

end Tensor

end Phase
end Ohmic
