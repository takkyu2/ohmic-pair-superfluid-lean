module

public import Ohmic.WindSeries
public import Ohmic.ReverseGram
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two real responses and the full complex winding expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

abbrev Matrix := ℤ → ℤ → ℝ

def phase (θ φ : ℝ) (w : ℤ × ℤ) := θ * w.1 + φ * w.2
def Z (K : Matrix) (θ φ : ℝ) := ∑' w : ℤ × ℤ, Real.cos (phase θ φ w) * K w.1 w.2
def C (θ : ℝ) (w : ℤ) := Real.cos (θ*w)
def S (θ : ℝ) (w : ℤ) := Real.sin (θ*w)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem cb (θ : ℝ) : BM (fun x => C θ (winding a x) * single N β t U x) :=
  BM.mul ⟨(measurable_of_countable (C θ)).comp (wind_meas a),1,zero_le_one,
    fun _ => Real.abs_cos_le_one _⟩ (singleBM ..)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem sb (θ : ℝ) : BM (fun x => S θ (winding a x) * single N β t U x) :=
  BM.mul ⟨(measurable_of_countable (S θ)).comp (wind_meas a),1,zero_le_one,
    fun _ => Real.abs_sin_le_one _⟩ (singleBM ..)

theorem expansion (d : Bool) (θ φ : ℝ) :
    Z (Mwind d N β u ρ t U a) θ φ =
    response d N β u ρ t U a (C θ) (C φ) - response d N β u ρ t U a (S θ) (S φ) := by
  have h := (split N β u ρ t U a d (C θ) (C φ) (cb ..) (cb ..)).sub
    (split N β u ρ t U a d (S θ) (S φ) (sb ..) (sb ..))
  simpa only [Z,phase,C,S,Real.cos_add,sub_mul] using h.tsum_eq

theorem odd (d : Bool) (hβ : 0 ≤ β) (ht : ∀ e, t e.swap = t e)
    (ha : ∀ e, a e.swap = -a e) (θ φ : ℝ) :
    ∑' w : ℤ × ℤ, Real.sin (phase θ φ w) * Mwind d N β u ρ t U a w.1 w.2 = 0 := by
  let f := fun w : ℤ × ℤ => Real.sin (phase θ φ w) * Mwind d N β u ρ t U a w.1 w.2
  have hh (w : ℤ × ℤ) : f (-w) = -f w := by
    simp only [f,phase,Prod.fst_neg,Prod.snd_neg,Reverse.coeff N β u ρ U hβ ht ha,
      Int.cast_neg,mul_neg,← neg_add,Real.sin_neg,neg_mul]
  have he := (Equiv.neg (ℤ × ℤ)).tsum_eq f
  simp only [Equiv.neg_apply,hh,tsum_neg] at he
  exact neg_eq_self.mp he

theorem complex_expansion (d : Bool) (hβ : 0 ≤ β) (ht : ∀ e, t e.swap = t e)
    (ha : ∀ e, a e.swap = -a e) (θ φ : ℝ) :
    HasSum (fun w : ℤ × ℤ =>
      Complex.exp ((phase θ φ w:ℂ) * Complex.I) * Mwind d N β u ρ t U a w.1 w.2)
      (Z (Mwind d N β u ρ t U a) θ φ : ℂ) := by
  have hm := moments N β u ρ t U a d 0 0 (by decide) (by decide)
  simp only [pow_zero,one_mul] at hm
  have hs : Summable (fun w : ℤ × ℤ =>
      Complex.exp ((phase θ φ w:ℂ) * Complex.I) * Mwind d N β u ρ t U a w.1 w.2) := by
    refine .of_norm_bounded hm fun w => ?_
    simp [Complex.norm_exp]
  convert hs.hasSum using 1
  apply Complex.ext
  · rw [Complex.re_tsum hs]
    simp [Z,Complex.exp_re]
  rw [Complex.im_tsum hs]
  simpa [Complex.exp_im] using (odd N β u ρ t U a d hβ ht ha θ φ).symm

end Ohmic.Fourier
