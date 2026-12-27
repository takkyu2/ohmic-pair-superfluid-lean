module

public import Ohmic.EvenDisk

/-! Pair opposite perturbations to remove the linear term in the one-edge comparison. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Metric

variable {E : Type} {R B M : ℝ}
    {F : (E → ℂ) → ℂ} {u v : E → ℝ} {e : E}

def both (F : (E → ℂ) → ℂ) (u : E → ℝ) (z : ℂ) :=
  F (ray u z) * F (ray u (-z))

theorem both_neg (F : (E → ℂ) → ℂ) (u : E → ℝ) (z : ℂ) :
    both F u (-z) = both F u z := by simp [both,mul_comm]

theorem ray_bound (hM : 0 < M) (hu : ∀ i, |u i| ≤ M) {z : ℂ} (hz : ‖z‖ < R/M)
    (i : E) : ‖ray u z i‖ ≤ R := by
  rw [ray,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)).trans (lt_div_iff₀ hM |>.mp hz).le

namespace Disk

variable (h : Disk F R B)
include h

theorem differentiable (u : E → ℝ) : Differentiable ℂ (both F u) := by
  have hd := (h.entire u).comp (differentiable_id.neg)
  exact (h.entire u).mul hd

theorem both_nonzero (hM : 0 < M) (hu : ∀ i, |u i| ≤ M)
    {z : ℂ} (hz : ‖z‖ < R/M) : both F u z ≠ 0 :=
  mul_ne_zero (h.nz _ (ray_bound hM hu hz))
    (h.nz _ (ray_bound hM hu (by rwa [norm_neg])))

theorem both_real (u : E → ℝ) :
    ‖both F u 1‖ = ‖F (fun i => (u i:ℂ))‖ ^ 2 := by
  have he : ray u (-1) = fun i => -(u i:ℂ) := by funext i; simp [ray]
  have ho : ray u 1 = fun i => (u i:ℂ) := by funext i; simp [ray]
  rw [both,he,ho,h.mirror,norm_mul,norm_star,sq]

theorem both_ratio (hM : 0 < M) (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M)
    (he : ∀ i, i ≠ e → u i = v i) {z : ℂ} (hz : ‖z‖ < R/M) :
    ‖both F u z / both F v z‖ ≤ B^2 := by
  have hb (t : ℂ) (ht : ‖t‖ < R/M) :
      ‖F (ray u t)‖ ≤ B * ‖F (ray v t)‖ :=
    h.change _ _ (ray_bound hM hu ht) (ray_bound hM hv ht) e
      (fun i hi => by simp only [ray,he i hi])
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.both_nonzero hM hv hz)),
    both,both,norm_mul,norm_mul,sq,mul_mul_mul_comm B]
  exact mul_le_mul (hb _ hz) (hb _ (by simpa using hz)) (norm_nonneg _)
    (mul_nonneg h.const.le (norm_nonneg _))

theorem ratio (hM : 0 < M) (hl : M < R) (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M)
    (he : ∀ i, i ≠ e → u i = v i) :
    ‖both F u 1 / both F v 1‖ ≤ 1 + (B^2+1) * (1/(R/M))^2 := by
  have hr := (one_lt_div hM).mpr hl
  refine even_schwarz (f:=fun z => both F u z / both F v z) hr
    ((h.differentiable u).differentiableOn.div (h.differentiable v).differentiableOn
      (fun z hz => h.both_nonzero hM hv (by simpa using hz))) (fun z => ?_) ?_
      (fun z => h.both_ratio hM hu hv he)
  · rw [both_neg,both_neg]
  have h₀ := h.both_nonzero hM hv (z:=0) (by rw [norm_zero]; linarith)
  have hh (w : E → ℝ) : ray w 0 = 0 := by ext; simp [ray]
  rw [← div_self h₀]
  simp only [both,neg_zero,hh]

end Disk

end Clock.Dyson

end Phase
end Ohmic
