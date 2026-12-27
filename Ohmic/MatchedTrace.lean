module

public import Ohmic.MatchedCommon
public import Ohmic.WindFree
public import Ohmic.WindCounter
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The common partition function is a positive multiple of the reflected trace. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Matched

open Classical

open Ohmic.Fourier
variable {K H : Fourier.Matrix} {r : ℝ}

theorem twist (h : ∀ w v, K w (-v) = r * H w v) (θ φ : ℝ) :
    Z K θ φ = r * Z H θ (-φ) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun w => (w.1,-w.2), fun w => (w.1,-w.2),
      fun w => by simp,fun w => by simp⟩
  rw [Z,Z,← e.tsum_eq (fun w => Real.cos (Fourier.phase θ φ w) * K w.1 w.2),← tsum_mul_left]
  apply tsum_congr
  intro w
  change Real.cos (θ*w.1 + φ*((-w.2:ℤ):ℝ)) * K w.1 (-w.2) = _
  rw [h,Int.cast_neg,Fourier.phase]
  simp only [neg_mul,mul_neg]
  ring

theorem mixed (h : ∀ w v, K w (-v) = r * H w v) (hr : 0 < r)
    (hp : ∀ θ φ, 0 < Z H θ φ) (β ℓ V : ℝ) :
    drag K β ℓ V = -drag H β ℓ V := by
  have hg : logSlope K = fun y => logSlope H (-y) := by
    funext y
    have he : (fun x => Real.log (Z K x y)) = fun x => Real.log r + Real.log (Z H x (-y)) := by
      funext x
      rw [twist h,Real.log_mul hr.ne' (hp x _).ne']
    rw [logSlope,he,deriv_const_add,logSlope]
  rw [drag,drag,hg,deriv_comp_neg,neg_zero,mul_neg]

theorem gram (h : ∀ w v, K w (-v) = r * H w v) (S : Finset ℤ) (b : ℤ → ℝ) :
    quad (fun w v => K w (-v)) S b = r * quad H S b := by
  simp only [quad,h,Finset.mul_sum,mul_left_comm (b _ * b _) r]

end Ohmic.Matched
