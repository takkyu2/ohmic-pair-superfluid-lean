module

public import QXY.ClockKernel
public import QXY.Push
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Poisson differences and their uniform discrete logarithmic curvature. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

namespace Bessel

variable {t : ℝ}

def d (t : ℝ) := onInt (poisson t)

def I (t : ℝ) := difference (d t)

theorem law (ht : 0 < t) : CountLaw (d t) := by
  have he : damp t 0 = poisson t := by funext k; simp [damp,penalty]
  simpa [d,he] using damp_law ht (le_refl (0:ℝ))

theorem pos (ht : 0 < t) (j : ℤ) : 0 < I t j := (law ht).difference_pos j

theorem even (t : ℝ) (j : ℤ) : I t (-j) = I t j := diff_even _ _

theorem weight (ht : 0 < t) : Weight (I t) :=
  ⟨fun j => (pos ht j).le,(law ht).diff_summable⟩

theorem bound (ht : 0 < t) (j : ℤ) : I t j ≤ I t 0 := by
  have h := law ht
  have ha := sum_cauchy (h.pair_sum j)
    ((Equiv.addRight j).hasSum_iff.mpr (h.pair_sum 0)) (h.pair_sum 0) (h.difference_pos _)
    (fun _ => h.pair_nn ..) (h.pair_nn _) (fun k => by simp [pairWt,sq]; ring_nf; exact le_rfl)
  exact le_of_sq_le_sq (ha.trans_eq (sq _).symm) (pos ht _).le

theorem one_step (ht : 0 < t) (j : ℤ) :
    ((j:ℝ)+1)*d t (j+1) = t*d t j := by
  by_cases hj : 0 ≤ j
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat,by omega⟩
    rw [d,← Nat.cast_add_one,onInt_nat,onInt_nat,Int.cast_natCast]
    simpa [damp,penalty] using damp_step t 0 k
  rcases lt_or_eq_of_le (show j ≤ -1 by omega) with h|h
  · rw [(law ht).off _ (by omega),(law ht).off _ (by omega),mul_zero,mul_zero]
  rw [h,(law ht).off (-1) (by decide)]
  simp

theorem ratio (ht : 0 < t) (j : ℤ) :
    d t j ^ 2 = (d t (j-1) + d t j/t) * d t (j+1) := by
  have hh := one_step ht (j-1)
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one,sub_add_cancel] at hh
  apply mul_left_cancel₀ ht.ne'
  rw [← mul_assoc t, mul_add,mul_div_cancel₀ _ ht.ne',← hh]
  linarith only [congrArg (fun z => z*d t j) (one_step ht j)]

theorem cauchy (ht : 0 < t) (j : ℤ) :
    I t j ^ 2 ≤ (I t (j-1)+I t j/t) * I t (j+1) := by
  have h := law ht
  refine sum_cauchy (h.pair_sum j) ((h.pair_sum (j-1)).add ((h.pair_sum j).div_const t))
    (h.pair_sum (j+1)) (h.difference_pos _) (fun k =>
      add_nonneg (h.pair_nn ..) (div_nonneg (h.pair_nn ..) ht.le)) (h.pair_nn _) ?_
  intro k
  simp only [pairWt,← add_assoc,← add_sub_assoc,mul_pow]
  rw [ratio ht (k+j)]
  exact le_of_eq (by ring)

theorem log_bound (ht : 0 < t) (j : ℤ) :
    (1-1/t)*I t j ^ 2 ≤ I t (j-1)*I t (j+1) := by
  simp only [div_eq_mul_inv] at *
  have L := cauchy ht j
  rw [div_eq_mul_inv] at L
  rcases le_total (I t (j+1)) (I t j) with h|h
  · linarith only [L,mul_le_mul_of_nonneg_left h (mul_nonneg (pos ht j).le (inv_nonneg.mpr ht.le))]
  rcases le_total (I t (j-1)) (I t j) with k|k
  · have hh := cauchy ht (-j)
    rw [show -j-1 = -(j+1) by omega,show -j+1 = -(j-1) by omega,
      even,even,even,div_eq_mul_inv] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left k (mul_nonneg (pos ht j).le (inv_nonneg.mpr ht.le))]
  refine (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity : 0 ≤ 1/t))).trans ?_
  rw [sq]
  exact mul_le_mul k h (pos ht _).le (pos ht _).le

theorem exp_sum (t : ℝ) : HasSum (d t) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact onInt_sum (NormedSpace.expSeries_div_hasSum_exp t)

theorem push (ht : 0 < t) :
    Push (fun k : ℤ × ℤ => d t k.1 * d t k.2) (fun k => k.1-k.2) (I t) := by
  intro j
  let F (p : ℤ × ℤ) := d t p.1 * d t p.2 * bit (p.1 - p.2 = j)
  have hi : Function.Injective (fun k : ℤ => (k+j,k)) := fun _ _ he => congrArg Prod.snd he
  apply (hi.hasSum_iff (f := F) (fun ⟨a,b⟩ h => ?_)).mp
  · refine ((law ht).pair_sum j).congr_fun fun k => ?_
    simp [F,pairWt,bit,add_sub_cancel_left]
  have hne : a - b ≠ j := fun he => h ⟨b,Prod.ext (by dsimp; omega) rfl⟩
  simp [F,bit,hne]

theorem total (ht : 0 < t) : HasSum (I t) (Real.exp (2*t)) := by
  rw [two_mul,Real.exp_add]
  have h := law ht
  exact shift_series ((exp_sum _).mul (exp_sum _)
    (h.summable.mul_of_nonneg h.summable h.nn h.nn)) (push ht)

end Bessel

end Phase
end Ohmic
