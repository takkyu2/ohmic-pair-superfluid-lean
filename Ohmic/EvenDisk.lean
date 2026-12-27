module

public import Ohmic.AnalyticWindow
public import Mathlib.Analysis.Complex.Schwarz

/-! A quadratic Schwarz estimate for an even quotient on a complex disk. -/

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

variable {R B : ℝ} {f : ℂ → ℂ}

theorem even_deriv (hd : DifferentiableAt ℂ f 0) (he : ∀ z, f (-z) = f z) :
    HasDerivAt f 0 0 := by
  have h := hd.hasDerivAt
  have h₁ : HasDerivAt f (deriv f 0) (-(0:ℂ)) := by simpa using h
  have h₂ : HasDerivAt (fun z => f (-z)) (deriv f 0 * (-1)) 0 :=
    h₁.comp 0 (hasDerivAt_id' (0:ℂ)).neg
  simp only [he,mul_neg,mul_one] at h₂
  have hz := (h₂.unique h)
  rwa [neg_eq_self.mp hz] at h

theorem even_schwarz (hR : 1 < R) (hd : DifferentiableOn ℂ f (ball 0 R))
    (he : ∀ z, f (-z) = f z) (h₀ : f 0 = 1) (hb : ∀ z, ‖z‖ < R → ‖f z‖ ≤ B) :
    ‖f 1‖ ≤ 1 + (B+1) * (1/R)^2 := by
  have h := even_deriv (hd.differentiableAt (ball_mem_nhds _ (by linarith))) he
  have ht := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (R₂:=B+1) (n:=1) (z:=1) hd (by
      intro z hz
      rw [mem_closedBall,dist_eq_norm,h₀]
      exact (norm_sub_le _ _).trans (add_le_add (hb z (by simpa using hz)) norm_one.le))
    (by simpa only [smul_zero,sub_zero,pow_one] using h.isLittleO.norm_right)
    (by simpa using hR)
  rw [dist_eq_norm,h₀,dist_zero_right,norm_one] at ht
  have hu := norm_sub_norm_le (f 1) 1
  rw [norm_one] at hu
  linarith

end Clock.Dyson

end Phase
end Ohmic
