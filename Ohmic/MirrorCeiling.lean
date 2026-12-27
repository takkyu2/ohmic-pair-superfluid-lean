module

public import Ohmic.MirrorCost

/-! Uniform domination of the two-line weight independently of the mesh. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)

theorem source_le (v : V) (c : Color V M) : |source s v c| ≤ 2*(M:ℝ) := by
  cases c with
  | none => simp [source]
  | some p =>
    have h (x : State V M) : ((x v).val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (x v).isLt
    simp only [source,Option.elim_some]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have he : |if s then (1:ℝ) else -1| = 1 := by split <;> simp
    rw [he,one_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),two_mul]
    exact add_le_add (h p.1) (h p.2)

theorem sources_le (v : V) (a b : Color V M) :
    |source s v a * source s v b| ≤ (2*(M:ℝ))^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul (source_le s v a) (source_le s v b) (abs_nonneg _) (by positivity)

variable [Fintype V]

def levelBound (M : ℕ) := ∑ c : Color V M, |level s ρ u c|

theorem level_le (c : Color V M) : |level s ρ u c| ≤ levelBound s ρ u M :=
  single_le_sum (f:=fun a => |level s ρ u a|) (fun _ _ => abs_nonneg _) (mem_univ c)

theorem debit_le (hβ : 0 ≤ β) [NeZero n] (w : Word (Color V M) n) :
    ∑ i, debit s ρ u β n (w i) ≤ β * levelBound s ρ u M := by
  refine (sum_le_sum (g:=fun _ => β * levelBound s ρ u M / n) fun i _ => ?_).trans ?_
  · rw [debit,← neg_div,← mul_neg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (level_le s ρ u _)) hβ) (Nat.cast_nonneg _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  exact le_rfl

def ceiling (β : ℝ) (M : ℕ) :=
  Real.exp (β * levelBound s ρ u M + ∑ v, β * (ρ v).real Set.univ * (2*(M:ℝ))^2)

variable [∀ v, IsFiniteMeasure (ρ v)]

theorem mass_le (hβ : 0 ≤ β) [NeZero n] (w : Word (Color V M) n) :
    |mass s ρ u β w| ≤ ceiling s ρ u β M := by
  rw [mass,weight,ceiling,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  refine add_le_add (debit_le s ρ u hβ w) (sum_le_sum fun v _ => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (memory (ρ v) β n) hβ) (sq_nonneg (2*(M:ℝ))))
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [interaction,mul_assoc (β * _)]
  have hp : 0 ≤ kernelSum (ρ v) β n (gap i j) := integral_nonneg fun _ => coeff_nn ..
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (sources_le s v _ _)) (mul_nonneg hβ hp)

end Ohmic.Mirror
