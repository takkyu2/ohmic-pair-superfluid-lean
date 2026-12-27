module

public import Ohmic.ChaosBasis
public import Mathlib.Analysis.Normed.Group.Tannery

/-! A coefficient test using only positive real rescalings. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset



variable {a : ℕ → ℝ}

theorem first (h : ∀ t : ℝ, 0 < t → HasSum (fun i => t^i * a i) 0) : a 0 = 0 := by
  have hs : Summable a := by simpa using (h 1 one_pos).summable
  have hl : Tendsto (fun t : ℝ => ∑' i, t^i * a i) (𝓝[>] 0)
      (𝓝 (∑' i, (0:ℝ)^i * a i)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm
      (fun i => (show Continuous (fun t : ℝ => t^i * a i) by fun_prop).continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with t ht ht' i
    rw [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht'.le)
  have he : (∑' i, (0:ℝ)^i * a i) = a 0 := by
    rw [tsum_eq_single 0 (fun i hi => by simp [zero_pow hi]),pow_zero,one_mul]
  rw [he] at hl
  exact tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h t ht).tsum_eq.symm))

theorem powers (h : ∀ t : ℝ, 0 < t → HasSum (fun i => t^i * a i) 0) (n : ℕ) :
    a n = 0 := by
  induction n generalizing a with
  | zero => exact first h
  | succ n ih =>
    apply ih (a:=fun i => a (i+1))
    intro t ht
    have he := (hasSum_nat_add_iff' 1).mpr (h t ht)
    simp only [Finset.sum_range_one,pow_zero,first h,mul_zero,sub_zero] at he
    have hs := he.mul_left t⁻¹
    rw [mul_zero] at hs
    refine hs.congr_fun fun i => ?_
    rw [pow_succ',mul_assoc,inv_mul_cancel_left₀ ht.ne']

end Ohmic.Fock.Chaos
