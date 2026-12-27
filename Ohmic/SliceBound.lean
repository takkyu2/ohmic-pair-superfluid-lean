module

public import Ohmic.SliceEnergy

/-! A mesh-independent majorant for the signed hopping series. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

omit [Fintype V] in
theorem tip_le (m : State V M) (e : V × V) : tip m e ≤ (M:ℝ)+1 := by
  have hu (j : V) : ((m j).val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (m j).isLt
  rw [tip,Real.sqrt_le_iff,sq]
  exact ⟨by positivity,mul_le_mul (le_trans (hu _) (by linarith)) (add_le_add_left (hu _) _)
    (by positivity) (by positivity)⟩

theorem amp_le (q : V → ℤ) (b : Arc V) : ‖amplitude D q b‖ ≤ 1 := by
  cases b with
  | none => simp [amplitude]
  | some e =>
    rw [amplitude]
    split
    · simp
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_of_pos (rate_pos ..),abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ tip (pack M q) e from Real.sqrt_nonneg _),
      div_le_iff₀ (rate_pos ..),one_mul,rate]
    have ht := single_le_sum (f:=fun b => |D.t b|) (fun _ _ => abs_nonneg _) (mem_univ e)
    have ht' : 0 ≤ tip (pack M q) e := Real.sqrt_nonneg _
    gcongr
    · linarith [abs_nonneg D.β]
    · linarith
    · exact tip_le _ _

def envelope := Real.exp (|D.β| * size D)

theorem local_le (n : ℕ) (q : V → ℤ) (b : Arc V) :
    ‖localWeight D n q b‖ ≤ Real.exp (|D.β| * size D / n) := by
  rw [localWeight]
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (amp_le ..)).trans ?_
    rw [Real.exp_le_exp]
    apply (neg_le_abs _).trans
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    gcongr
    exact price_le ..
  rw [norm_zero]
  exact (Real.exp_pos _).le

theorem entry_le (n : ℕ) [NeZero n] (m : State V M) (y : Tape V n) :
    ‖entryWeight D n m m y‖ ≤ envelope D := by
  unfold entryWeight envelope
  split
  · rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => local_le D n (stock m y i.val) (y i))).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  rw [norm_zero]
  exact (Real.exp_pos _).le

theorem diag_le (n : ℕ) [NeZero n] (m : State V M) (y : Tape V n) :
    ‖diagWeight D n m y‖ ≤ envelope D := by
  rw [diagWeight,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  exact entry_le ..

theorem sample_le (n : ℕ) [NeZero n] (m : State V M) (l : Fin k → V × V)
    (u : Fin k → ℝ) : ‖sampling (diagWeight D n m) l u‖ ≤ envelope D := by
  unfold sampling sampled
  split
  · exact diag_le ..
  rw [norm_zero]
  exact (Real.exp_pos _).le

end Ohmic.Slice
