module

public import Ohmic.LevelVacuum

/-! A uniform factorial bound for every column reconstructed from the vacuum. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

def growth (x : ℝ → ℕ → ℝ) := ∃ A R : ℝ, 0 ≤ A ∧ 1 ≤ R ∧
  ∀ t ∈ Icc (0:ℝ) 1, ∀ n, |x t n| * n.factorial ≤ A * R^n

variable {x y : ℝ → ℕ → ℝ}

theorem uniform_abs {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ R := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max B 1,le_max_right .., fun t ht =>
    (show |f t| ≤ B by simpa using hB t ht).trans (le_max_left ..)⟩

theorem growth.shift (h : growth x) : growth (fun t n => prev (x t) n) := by
  obtain ⟨A,R,hA,hR,h⟩ := h
  have hr : 1 ≤ 2*R := by linarith
  refine ⟨A,2*R,hA,hr,fun t ht n => ?_⟩
  have h0 : 0 < R := by linarith
  cases n with
  | zero => simpa [prev] using hA
  | succ n =>
    have hl : (n+1:ℝ) ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    have hg := mul_le_mul (h t ht n) hl (by positivity) (by positivity)
    simp only [prev,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ A*(2*R)^n by positivity)
    simp only [pow_succ,mul_pow] at hm ⊢
    linarith only [hg,hm]

theorem growth.scale (h : growth x) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    growth (fun t n => f t * x t n) := by
  obtain ⟨A,R,hA,hR,h⟩ := h
  obtain ⟨B,hB,g⟩ := uniform_abs hf
  have hR' : 0 < R := by linarith
  refine ⟨B*A,R,mul_nonneg (by linarith) hA,hR,fun t ht n => ?_⟩
  rw [abs_mul,mul_assoc,mul_assoc]
  exact mul_le_mul (g t ht) (h t ht n) (by positivity) (by linarith)

theorem growth.add (h : growth x) (g : growth y) : growth (fun t n => x t n + y t n) := by
  obtain ⟨A,R,hA,hR,h⟩ := h
  obtain ⟨B,S,hB,hS,g⟩ := g
  refine ⟨A+B,max R S,by positivity,hR.trans (le_max_left ..),fun t ht n => ?_⟩
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg n.factorial)).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add ((h t ht n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (le_max_left ..) n) hA))
    ((g t ht n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (le_max_right ..) n) hB))

theorem column_growth (a : ℝ) (hr : BM r) (j : ℕ) :
    growth (fun t => column a r t j) := by
  induction j with
  | zero =>
    refine growth.scale (x:=fun t => coef (past a r t)) ?_ (scalar_evol a hr).exponential.continuous
    obtain ⟨R,hR,h⟩ := uniform_abs (past_evol a hr).continuous
    refine ⟨1,R,zero_le_one,hR,fun t ht n => ?_⟩
    change |coef (past a r t) n| * (n.factorial:ℝ) ≤ 1 * R^n
    rw [coef,abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < n.factorial),
      div_mul_cancel₀ _ (by positivity),one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) n
  | succ j ih =>
    exact (ih.scale (start_evol a hr).continuous).add (ih.shift.scale (heat_cont a).continuousOn)

end Ohmic.Level
