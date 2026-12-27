module

public import Ohmic.LevelEnergy
public import Mathlib.Analysis.PSeries

/-! The harmonic series removes the boundary error for every bounded Hilbert-space column. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

variable {x : ℝ → ℕ → ℝ} {t : ℝ}

def bounded (x : ℝ → ℕ → ℝ) := ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ n, mass (x t) n ≤ C

theorem driven.tail (hx : driven a r x) (hb : bounded x) (ht : t ∈ Icc (0:ℝ) 1) :
    Summable (fun n => ∫ s in (0:ℝ)..t, weight (x s) n) := by
  obtain ⟨C,h⟩ := hb
  have hc (n : ℕ) : ContinuousOn (fun s => weight (x s) n) (uIcc (0:ℝ) t) := by
    rw [uIcc_of_le ht.1]
    exact (hx.cts n).mono (Icc_subset_Icc_right ht.2)
  refine summable_of_sum_range_le (c:=∫ _s in (0:ℝ)..t, C)
    (fun n => intervalIntegral.integral_nonneg ht.1 (fun s _ => weight_nn _ _)) fun n => ?_
  rw [← intervalIntegral.integral_finsetSum (f:=fun n s => weight (x s) n)
    (fun n _ => (hc n).intervalIntegrable)]
  refine intervalIntegral.integral_mono_on ht.1
    (ContinuousOn.intervalIntegrable (continuousOn_finsetSum _ (fun n _ => hc n)))
    intervalIntegrable_const (fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩ n)

theorem driven.contraction (hx : driven a r x) (ha : 0 < a) (hb : bounded x)
    {C : ℝ} (h₀ : ∀ n, mass (x 0) n ≤ C) (ht : t ∈ Icc (0:ℝ) 1) (k : ℕ) :
    mass (x t) k ≤ C := by
  by_contra! he
  have h : 0 < mass (x t) k - C := by linarith
  refine Real.not_summable_one_div_natCast (Summable.of_norm_bounded_eventually
    ((hx.tail hb ht).mul_left (2*a/(mass (x t) k - C))) ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  cases n with
  | zero => omega
  | succ m =>
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((m+1 : ℕ):ℝ)),Nat.cast_succ]
    have hm := hx.finite ha ht m
    have hn' := increasing (x t) (show k ≤ m+1 by omega)
    field_simp
    linarith only [hm,hn',h₀ (m+1)]

end Ohmic.Level
