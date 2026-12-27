module

public import Ohmic.Bernoulli

/-! An explicit uniform-in-current additive lower bound from the doublet clocks. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {b n B : ℕ} {J t a u l : ℝ}

def bernoulliError (B : ℕ) (t : ℝ) := Real.exp (4*t) * ((4*t)^2 / B)

theorem pulse_fourier {X : Type} [AddCommGroup X] [Fintype X] (χ : Ch X)
    (hb : 0 < (B:ℝ)) (he : 2 * (B:ℝ) * geom u l n = t) :
    Expansion (fun x => (1 + (2*t + 2*t*cs χ x)/B)^B)
      (fun y : Stream B n => pulses u l y) (fun y => χ ^ flux true y) := by
  intro x
  convert hasSum_fintype (fun y : Stream B n => (pulses u l y : ℂ) * (χ ^ flux true y) x) using 1
  rw [pulses_char]
  have h : geom u l n * (4+4*cs χ x) = (2*t + 2*t*cs χ x)/B := by
    rw [← he]
    field_simp
    ring
  rw [h,Complex.ofReal_pow]

theorem pulse_error {X : Type} [AddCommGroup X] [Fintype X] (χ : Ch X)
    (hb : 0 < (B:ℝ)) (ht : 0 < t) (x : X) :
    |Real.exp (2*t) * Real.exp (2*t*cs χ x) - (1 + (2*t + 2*t*cs χ x)/B)^B| ≤
      bernoulliError B t := by
  have h := abs_le.mp (cs_abs χ x)
  have hl : 0 ≤ 2*t + 2*t*cs χ x := by nlinarith
  have hu : 2*t + 2*t*cs χ x ≤ 4*t := by nlinarith
  rw [← Real.exp_add]
  exact (exp_close hb hl).trans (mul_le_mul (Real.exp_le_exp.mpr hu)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hu _) hb.le)
    (by positivity) (Real.exp_pos _).le)

theorem pulse_lower (hb : 0 < (B:ℝ)) (ht : 0 < t) (hu : 0 ≤ u)
    (he : 2 * (B:ℝ) * geom u l n = t) (j : ℤ) :
    Real.exp (2*t) * Bessel.I t j - bernoulliError B t ≤
      ∑ y : Stream B n, pulses u l y * bit (flux true y = j) := by
  have hw : Weight (fun y : Stream B n => pulses u l y) :=
    ⟨fun _ => pulses_nn hu l _,(hasSum_fintype _).summable⟩
  simpa only [tsum_fintype] using extract_lower (q:=flux true) hw
    (fun k => pulse_fourier (testAngle k) hb he) ht (fun k => pulse_error (testAngle k) hb ht) j

end Clock

end Phase
end Ohmic
