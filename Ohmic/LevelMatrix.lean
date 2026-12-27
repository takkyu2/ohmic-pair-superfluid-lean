module

public import Ohmic.LevelSafe

/-! Summable matrix entries in orthonormal coordinates at any positive final time. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {q d : ℝ}

theorem geometric (hd : 0 < d) (hl : d < 1) :
    Summable (fun x : ℕ × ℕ => ((x.1:ℝ)+1)*d^x.1 * d^x.2) := by
  have h : ‖d‖ < 1 := by rwa [norm_eq_abs,abs_of_pos hd]
  have hi : Summable (fun j : ℕ => ((j:ℝ)+1)*d^j) := by
    simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 1 (r:=d) h).summable
  exact hi.mul_of_nonneg (summable_geometric_of_lt_one hd.le hl)
    (fun j => by dsimp; positivity) (fun j => by dsimp; positivity)

theorem entries_bound (hd : 0 < d) (hn : 0 ≤ q) (hq : q < 1)
    (b p z : ℝ) (j n : ℕ) :
    |factor j n * (exp z * ∑ k ∈ Finset.range (j+1), piece (d^2*q) b p j n k)| ≤
      (((j:ℝ)+1)*d^j*d^n) * (exp z * √(total q (b/d)*total q (p/d))) := by
  rw [mul_left_comm,Finset.mul_sum,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum (fun k _ => majorant hd hn hq b p j n k))) (exp_pos z).le).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one]
  exact le_of_eq (by ring)

theorem nuclear {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (r : ℝ → ℝ) :
    Summable (fun x : ℕ × ℕ => factor x.1 x.2 * column a r t x.1 x.2) := by
  let d := exp (-a*t/4)
  have hd : 0 < d := exp_pos _
  have hl : d < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hq : d^2 < 1 := by nlinarith
  have he : heat a t = d^2*d^2 := by
    unfold heat d
    rw [← exp_nat_mul,← exp_add]
    norm_num
    ring
  let b := start a r t
  let p := past a r t
  let C := exp (scalar a r t) * √(total (d^2) (b/d) * total (d^2) (p/d))
  refine Summable.of_norm_bounded ((geometric hd hl).mul_right C) fun x => ?_
  simp only [Real.norm_eq_abs,entries,he]
  exact entries_bound hd (sq_nonneg d) hq b p _ _ _

end Ohmic.Level
