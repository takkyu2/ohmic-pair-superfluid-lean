module

public import Ohmic.LevelBinomial
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Absolute convergence of the trace and the exact free-oscillator normalization. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {q : ℝ}

theorem row (hq : |q| < 1) (z : ℝ) (k : ℕ) :
    HasSum (fun n => term q z n k) ((1 / (1-q)) * coef (z/(1-q)) k) := by
  have he : 1-q ≠ 0 := (sub_pos.mpr ((le_abs_self q).trans_lt hq)).ne'
  have hs : ∑ n ∈ Finset.range k, term q z n k = 0 := by
    exact Finset.sum_eq_zero fun n hn => by
      simp [term,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)]
  apply (hasSum_nat_add_iff' k).mp
  rw [hs,sub_zero]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k (r:=q)
    (by rwa [Real.norm_eq_abs])).mul_right (coef z k)
  have hz : 1/(1-q)^(k+1) * coef z k = 1/(1-q) * coef (z/(1-q)) k := by
    rw [pow_succ,coef,coef,div_pow]
    field_simp
  rw [hz] at h
  simpa only [term,Nat.add_sub_cancel] using h

theorem rows (hq : |q| < 1) (z : ℝ) :
    HasSum (fun k => ∑' n, term q z n k) (1/(1-q) * exp (z/(1-q))) := by
  rw [Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (z/(1-q))).mul_left _).congr_fun fun k => ?_
  exact (row hq z k).tsum_eq

theorem joint (hq : |q| < 1) (hn : 0 ≤ q) (z : ℝ) :
    HasSum (fun p : ℕ × ℕ => term q z p.2 p.1) (1/(1-q) * exp (z/(1-q))) := by
  have hs : Summable (fun p : ℕ × ℕ => term q |z| p.2 p.1) := by
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun k => (row hq |z| k).summable,
      (rows hq |z|).summable⟩
    intro p
    change 0 ≤ term _ _ _ _
    unfold term coef
    positivity
  have hm : Summable (fun p : ℕ × ℕ => term q z p.2 p.1) := by
    refine Summable.of_norm_bounded hs (fun p => le_of_eq ?_)
    simp [term,coef,abs_of_nonneg hn]
  exact hm.hasSum_iff.mpr (hm.tsum_prod.trans (rows hq z).tsum_eq)

theorem series (hq : |q| < 1) (hn : 0 ≤ q) (z : ℝ) :
    HasSum (fun n => ∑ k ∈ Finset.range (n+1), term q z n k) (1/(1-q) * exp (z/(1-q))) := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (joint hq hn z)
  refine h.prod_fiberwise fun n => hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have he : n < k := by rw [Finset.mem_range] at hk; omega
  change term q z n k = 0
  simp [term,Nat.choose_eq_zero_of_lt he]

theorem trace {a : ℝ} (ha : 0 < a) (r : ℝ → ℝ) :
    HasSum (fun n => column a r 1 n n)
      (exp (scalar a r 1 + start a r 1 * past a r 1 / (1-heat a 1)) / (1-heat a 1)) := by
  have hp : 0 < heat a 1 := exp_pos _
  have hq : |heat a 1| < 1 := by rw [abs_of_pos hp,heat,exp_lt_one_iff]; linarith
  rw [exp_add,div_eq_mul_inv]
  convert ((series hq hp.le (start a r 1 * past a r 1)).mul_left (exp (scalar a r 1))) using 1
  · exact funext diagonal
  ring

end Ohmic.Level
