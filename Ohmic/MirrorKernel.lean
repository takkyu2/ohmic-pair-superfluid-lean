module

public import Ohmic.MirrorField

/-! Discrete periodic oscillator kernel with source-independent total mass at most one. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Bath

variable {k n : ℕ} {a β : ℝ}

def raw (n : ℕ) (a t : ℝ) := wave a (t/n) / Bath.norm a / (n:ℝ)^2

def total (n : ℕ) (a : ℝ) := ∑ i : Fin n, ∑ j : Fin n, raw n a (gap i j)

def coeff (n : ℕ) (a t : ℝ) := raw n a t / max 1 (total n a)

theorem raw_nn (n : ℕ) (a t : ℝ) : 0 ≤ raw n a t :=
  div_nonneg (div_nonneg (wave_pos ..).le (norm_pos _).le) (sq_nonneg _)

theorem coeff_nn (n : ℕ) (a t : ℝ) : 0 ≤ coeff n a t :=
  div_nonneg (raw_nn ..) (le_trans zero_le_one (le_max_left ..))

theorem coeff_sum (n : ℕ) (a : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, coeff n a (gap i j) ≤ 1 := by
  simp only [coeff,← sum_div]
  exact (div_le_one (by positivity : 0 < max 1 (total n a))).mpr (le_max_right ..)

theorem coeff_le (a : ℝ) (i j : Fin n) : coeff n a (gap i j) ≤ 1 := by
  refine le_trans ?_ (coeff_sum n a)
  exact (single_le_sum (f:=fun l => coeff n a (gap i l)) (fun _ _ => coeff_nn ..)
    (mem_univ j)).trans (single_le_sum
      (f:=fun r : Fin n => ∑ l : Fin n, coeff n a (gap r l))
      (fun r _ => sum_nonneg fun l _ => coeff_nn n a (gap r l)) (mem_univ i))

theorem raw_meas (n : ℕ) (β t : ℝ) : Measurable (fun a => raw n (β*a) t) := by
  have := norm_meas
  unfold raw wave
  fun_prop

theorem coeff_meas (n : ℕ) (β t : ℝ) : Measurable (fun a => coeff n (β*a) t) := by
  have h : Measurable (fun a => total n (β*a)) :=
    Finset.measurable_fun_sum _ fun _ _ =>
      Finset.measurable_fun_sum _ fun _ _ => raw_meas ..
  exact (raw_meas ..).div (measurable_const.max h)

variable (ρ : Measure ℝ) [IsFiniteMeasure ρ]

def kernelSum (β : ℝ) (n : ℕ) (t : ℝ) := ∫ a, coeff n (β*a) t ∂ρ

theorem coeff_int (β : ℝ) (i j : Fin n) :
    Integrable (fun a => coeff n (β*a) (gap i j)) ρ :=
  (integrable_const (1:ℝ)).mono' (coeff_meas ..).aestronglyMeasurable
    (.of_forall fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg (coeff_nn ..)]; exact coeff_le ..)

theorem exchange (β : ℝ) (F : Fin n → Fin n → ℝ) :
    (∫ a, ∑ i, ∑ j, coeff n (β*a) (gap i j) * F i j ∂ρ) =
      ∑ i, ∑ j, kernelSum ρ β n (gap i j) * F i j := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (coeff_int ρ β i j).mul_const (F i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (coeff_int ρ β i j).mul_const (F i j))]
  simp only [kernelSum,integral_mul_const]

theorem memory (β : ℝ) (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, kernelSum ρ β n (gap i j) ≤ ρ.real Set.univ := by
  have he := exchange ρ β (fun _ _ : Fin n => (1:ℝ))
  simp only [mul_one] at he
  rw [← he]
  have hi := integrable_finsetSum univ (fun i _ =>
    integrable_finsetSum univ (fun j _ => coeff_int ρ β (n:=n) i j))
  simpa using integral_mono hi (integrable_const (1:ℝ)) (fun _ => coeff_sum n _)

end Ohmic.Mirror
