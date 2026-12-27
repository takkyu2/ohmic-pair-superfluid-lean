module

public import Ohmic.Planes
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Differentiate a convergent weighted cosine series and its free energy twice at zero. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {Y : Type} {w : Y → ℝ} {X : Y → ℝ}

def cosine (w X : Y → ℝ) (t : ℝ) := ∑' a, w a * Real.cos (t * X a)

def velocity (w X : Y → ℝ) (t : ℝ) :=
  ∑' a, w a * (-Real.sin (t * X a) * X a)

theorem zero_cosine (w X : Y → ℝ) : cosine w X 0 = ∑' a, w a := by simp [cosine]

theorem zero_velocity (w X : Y → ℝ) : velocity w X 0 = 0 := by simp [velocity]

theorem sector_deriv (hw : Weight w) (hs : Summable (fun a => w a * X a)) (t : ℝ) :
    HasDerivAt (cosine w X) (velocity w X t) t := by
  have h0 : Summable (fun a => w a * Real.cos (0 * X a)) := by simpa using hw.sum
  refine hasDerivAt_tsum (g:=fun a t => w a * Real.cos (t * X a))
    (g':=fun a t => w a * (-Real.sin (t * X a) * X a)) hs.norm ?_ ?_ h0 t
  · intro a u
    simpa using (((hasDerivAt_id' u).mul_const (X a)).cos.const_mul (w a))
  intro a u
  simp only [norm_mul,norm_neg,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) (abs_nonneg _)

theorem velocity_deriv (hs : Summable (fun a => w a * (X a)^2)) :
    HasDerivAt (velocity w X) (-(∑' a, w a * (X a)^2)) 0 := by
  have h0 : Summable (fun a => w a * (-Real.sin (0 * X a) * X a)) := by simp
  let f := fun a t => w a * (-Real.sin (t * X a) * X a)
  let g := fun a t => w a * (-(Real.cos (t * X a) * X a) * X a)
  have hg (a u) : HasDerivAt (f a) (g a u) u := by
    simpa [f,g] using
      ((((hasDerivAt_id' u).mul_const (X a)).sin.neg.mul_const (X a)).const_mul (w a))
  have hd (a u) : ‖g a u‖ ≤ ‖w a * (X a)^2‖ := by
    simp only [g,sq,norm_mul,norm_neg,Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  unfold velocity
  simpa [f,g,sq,tsum_neg] using hasDerivAt_tsum hs.norm hg hd h0 0

end Clock.Dyson

end Phase
end Ohmic
