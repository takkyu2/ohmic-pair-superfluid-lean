module

public import Ohmic.Radical
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Normalization of a periodic oscillator

With a = βω, the positive density on the unit square is
a (exp(-a |s-t|) + exp(-a (1-|s-t|))) / (2(1-exp(-a))).
Use an integral for the normalizer so the value at zero also works.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Bath

def wave (a u : ℝ) : ℝ := Real.exp (-a * u) + Real.exp (-a * (1-u))

def norm (a : ℝ) : ℝ := ∫ u, wave a u ∂unitTime

def kernel (a s t : ℝ) := wave a |s-t| / norm a

theorem wave_pos (a u : ℝ) : 0 < wave a u := add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem wave_cont (a : ℝ) : Continuous (wave a) := by unfold wave; fun_prop

theorem norm_eq (a : ℝ) : norm a = ∫ t in (0:ℝ)..1, wave a t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

theorem norm_pos (a : ℝ) : 0 < norm a := by
  rw [norm_eq]
  exact intervalIntegral.integral_pos zero_lt_one (wave_cont _).continuousOn
    (fun t _ => (wave_pos _ t).le) ⟨0, left_mem_Icc.mpr zero_le_one,wave_pos _ _⟩

theorem norm_formula {a : ℝ} (ha : 0 < a) :
    norm a = 2 * (1 - Real.exp (-a)) / a := by
  let f : ℝ → ℝ := fun u => Real.exp (-a * u)
  have hc : Continuous f := by unfold f; fun_prop
  rw [norm_eq]
  change (∫ u in (0:ℝ)..1, (f u + f (1-u))) = _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable ..)
    ((show Continuous (fun u => f (1-u)) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_left f 1, sub_self,sub_zero]
  unfold f
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ha.ne'),
    integral_exp, smul_eq_mul, mul_zero, mul_one,Real.exp_zero]
  ring

theorem kernel_pos (a s t : ℝ) : 0 < kernel a s t :=
  div_pos (wave_pos _ _) (norm_pos _)

theorem kernel_symm (a s t : ℝ) : kernel a s t = kernel a t s := by
  rw [kernel, kernel, abs_sub_comm]

theorem kernel_cont (a s : ℝ) : Continuous (kernel a s) := by
  unfold kernel wave
  fun_prop

theorem norm_meas : Measurable norm := by
  have h : Measurable (Function.uncurry wave) := by unfold Function.uncurry wave; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν := unitTime)).measurable

theorem kernel_meas (β : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => kernel (β * p.1) p.2.1 p.2.2) := by
  unfold kernel wave
  have := norm_meas
  fun_prop

theorem row (a : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ t, kernel a s t ∂unitTime = 1 := by
  have h : Continuous (fun t => wave a |s-t|) := (wave_cont _).comp (by fun_prop)
  have h1 : (∫ t in (0:ℝ)..s, wave a |s-t|) = ∫ t in (0:ℝ)..s, wave a t := by
    calc
      _ = ∫ t in (0:ℝ)..s, wave a (s-t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs.1] at ht
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have h2 : (∫ t in s..(1:ℝ), wave a |s-t|) = ∫ t in s..(1:ℝ), wave a t := by
    calc
      _ = ∫ t in s..(1:ℝ), wave a (1+s-t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs.2] at ht
        dsimp only
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
        unfold wave
        rw [show 1 - (1+s-t) = -(s-t) by ring,show 1 - -(s-t) = 1+s-t by ring, add_comm]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left]
  unfold kernel
  rw [integral_div, unitTime, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 s)
      (h.intervalIntegrable s 1), h1, h2,
    intervalIntegral.integral_add_adjacent_intervals ((wave_cont _).intervalIntegrable ..)
      ((wave_cont _).intervalIntegrable ..), ← norm_eq,div_self (norm_pos _).ne']

theorem ae_time : ∀ᵐ s ∂unitTime, s ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem lrow (a : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∫⁻ t, ENNReal.ofReal (kernel a s t) ∂unitTime = 1 := by
  have h : Integrable (kernel a s) unitTime :=
    ((kernel_cont _ _).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h (.of_forall fun t => (kernel_pos _ _ t).le),
    row a hs, ENNReal.ofReal_one]

end Bath
end Ohmic
