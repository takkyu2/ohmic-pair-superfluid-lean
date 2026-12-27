module

public import Ohmic.MirrorKernel
public import Ohmic.Order

/-! Reflected oscillator kernels split into two positive rank-one contributions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Bath

variable {k n : ℕ} {a β : ℝ}

theorem rank_exp (c u : ℝ) (k : ℕ) :
    PSD (fun i j : Fin k => Real.exp (c + u*i.val + u*j.val)) := by
  have h := (PSD.rank (fun i : Fin k => Real.exp (u*i.val))).scale (Real.exp_pos c).le
  simpa only [Real.exp_add,mul_assoc] using h

theorem wave_psd (a : ℝ) (n k : ℕ) :
    PSD (fun i j : Fin k => wave a (gap (left i) (right j) / n)) := by
  let z := 2*(k:ℝ)-1
  have e (i j : Fin k) : wave a (gap (left i) (right j) / n) =
      Real.exp (-a*(z/n) + (a/n)*i.val + (a/n)*j.val) +
      Real.exp (-a*(1-z/n) + (-a/n)*i.val + (-a/n)*j.val) := by
    rw [gap_cross,wave]
    unfold z
    congr 2 <;> ring
  simp_rw [e]
  exact (rank_exp _ _ k).add (rank_exp _ _ _)

theorem coeff_psd (a : ℝ) (n k : ℕ) :
    PSD (fun i j : Fin k => coeff n a (gap (left i) (right j))) := by
  have hm : 0 < Bath.norm a := norm_pos a
  have h := (wave_psd a n k).scale
    (by positivity : 0 ≤ (Bath.norm a)⁻¹ * ((n:ℝ)^2)⁻¹ * (max 1 (total n a))⁻¹)
  simpa only [coeff,raw,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

variable {V : Type} (ρ : V → Measure ℝ) [∀ v, IsFiniteMeasure (ρ v)]

def interaction (β : ℝ) (n : ℕ) (v : V) (t : ℝ) :=
  β * kernelSum (ρ v) β n t

theorem good (hβ : 0 ≤ β) (n : ℕ) : Good n (interaction ρ β n) := by
  refine ⟨fun v => mul_nonneg hβ (integral_nonneg fun _ => coeff_nn ..), fun k hk v => ?_⟩
  have h (i j : Fin k) :
      Integrable (fun a => coeff n (β*a) (gap (left i) (right j))) (ρ v) :=
    coeff_int (ρ v) β ((left i).castLE hk) ((right j).castLE hk)
  exact (PSD.integral (.of_forall fun a => coeff_psd (β*a) n k) h).scale hβ

end Ohmic.Mirror
