module

public import Ohmic.WindTwistCS
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Taking the mixed derivative of a signed two-variable Fourier series. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical



def FiniteMoments (K : Matrix) : Prop :=
  ∀ j k : ℕ, j ≤ 2 → k ≤ 2 →
    Summable (fun w : ℤ × ℤ => |(w.1:ℝ)^j * (w.2:ℝ)^k * K w.1 w.2|)

def dLeft (K : Matrix) (θ φ : ℝ) :=
  ∑' w : ℤ × ℤ, (-Real.sin (phase θ φ w)*w.1) * K w.1 w.2

def crossMoment (K : Matrix) := ∑' w : ℤ × ℤ, (w.1:ℝ) * w.2 * K w.1 w.2

variable {K : Matrix}

theorem FiniteMoments.cosine (h : FiniteMoments K) (θ φ : ℝ) :
    Summable (fun w : ℤ × ℤ => Real.cos (phase θ φ w) * K w.1 w.2) := by
  have h0 := h 0 0 (by decide) (by decide)
  simp only [pow_zero,one_mul] at h0
  exact .of_norm_bounded h0 fun w => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem FiniteMoments.left (h : FiniteMoments K) (θ φ : ℝ) :
    HasDerivAt (fun u => Z K u φ) (dLeft K θ φ) θ := by
  have h1 := h 1 0 (by decide) (by decide)
  simp only [pow_one,pow_zero,mul_one] at h1
  refine hasDerivAt_tsum (g:=fun (w : ℤ × ℤ) x => Real.cos (phase x φ w)*K w.1 w.2)
    (g':=fun w x => (-Real.sin (phase x φ w)*w.1)*K w.1 w.2) h1 ?_ ?_ (h.cosine 0 φ) θ
  · intro w y
    simpa [phase] using
      ((((hasDerivAt_id' y).mul_const (w.1:ℝ)).add_const (φ*w.2)).cos.mul_const (K w.1 w.2))
  intro w y
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)

theorem FiniteMoments.right (h : FiniteMoments K) :
    HasDerivAt (Z K 0) 0 0 := by
  have h1 := h 0 1 (by decide) (by decide)
  simp only [pow_one,pow_zero,one_mul] at h1
  let g := fun (w : ℤ × ℤ) (x : ℝ) => Real.cos (phase 0 x w)*K w.1 w.2
  let d := fun (w : ℤ × ℤ) (x : ℝ) => (-Real.sin (phase 0 x w)*w.2)*K w.1 w.2
  have hg (w y) : HasDerivAt (g w) (d w y) y := by
    simpa [phase,d,g] using (((hasDerivAt_id' y).mul_const (w.2:ℝ)).cos.mul_const (K w.1 w.2))
  have he (w y) : ‖d w y‖ ≤ |(w.2:ℝ)*K w.1 w.2| := by
    simp only [d,Real.norm_eq_abs,abs_mul,abs_neg,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have hd := hasDerivAt_tsum h1 hg he (h.cosine 0 0) 0
  unfold Z
  simpa [g,d,phase] using hd

theorem FiniteMoments.mixed (h : FiniteMoments K) :
    HasDerivAt (dLeft K 0) (-crossMoment K) 0 := by
  have h1 := h 1 1 (by decide) (by decide)
  simp only [pow_one] at h1
  let g := fun (w : ℤ × ℤ) (x : ℝ) => (-Real.sin (phase 0 x w)*w.1)*K w.1 w.2
  let d := fun (w : ℤ × ℤ) (x : ℝ) => (-(Real.cos (phase 0 x w)*w.2)*w.1)*K w.1 w.2
  have hg (w y) : HasDerivAt (g w) (d w y) y := by
    simpa [phase,d,g] using (((((hasDerivAt_id' y).mul_const (w.2:ℝ)).sin.neg).mul_const
      (w.1:ℝ)).mul_const (K w.1 w.2))
  have he (w y) : ‖d w y‖ ≤ |(w.1:ℝ)*w.2*K w.1 w.2| := by
    rw [show (w.1:ℝ)*w.2 = (w.2:ℝ)*w.1 from mul_comm ..]
    simp only [d,Real.norm_eq_abs,abs_mul,abs_neg,mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
  have h0 : Summable (fun w => g w 0) := by simp [g,phase]
  have hd := hasDerivAt_tsum h1 hg he h0 0
  unfold dLeft
  simpa [crossMoment,g,d,phase,tsum_neg,mul_comm ((_:ℤ):ℝ) ((_:ℤ):ℝ)] using hd

def logSlope (K : Matrix) (y : ℝ) := deriv (fun x => Real.log (Z K x y)) 0

def drag (K : Matrix) (β ℓ V : ℝ) := -(ℓ^2/(β*V))*deriv (logSlope K) 0

theorem FiniteMoments.curvature (h : FiniteMoments K) (h0 : 0 < Z K 0 0) :
    HasDerivAt (logSlope K) (-(crossMoment K / Z K 0 0)) 0 := by
  have he : logSlope K =ᶠ[𝓝 0] fun y => dLeft K 0 y / Z K 0 y := by
    filter_upwards [h.right.continuousAt.eventually (lt_mem_nhds h0)] with y hy
    exact ((h.left 0 y).log (ne_of_gt hy)).deriv
  have hh := (h.mixed.div h.right h0.ne').congr_of_eventuallyEq he
  convert hh using 1
  simp only [mul_zero,sub_zero,neg_mul]
  field_simp

theorem FiniteMoments.normalized (h : FiniteMoments K) (h0 : 0 < Z K 0 0) (β ℓ V : ℝ) :
    drag K β ℓ V = (ℓ^2/(β*V)) * (crossMoment K / Z K 0 0) := by
  rw [drag,(h.curvature h0).deriv,neg_mul_neg]

end Ohmic.Fourier
