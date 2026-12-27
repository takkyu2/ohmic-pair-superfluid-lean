module

public import Ohmic.Excursion

/-! Reduction of the microscopic dissipative clock sum to independent pinned intervals. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {E V : Type} [Fintype E] [Fintype V] {B n : ℕ}
    {w C J T : ℝ} {d : E → Mark → V → ℤ}

def pinEnergy (z : Fin (n+1) → V → ℤ) (c : ℝ) (k : Fin (n+1)) :=
  ∑ i, -(c * bit (z i ≠ z k))

omit [Fintype V] in
theorem pin_mean (z : Fin (n+1) → V → ℤ) (C B : ℝ) :
    mean (pinEnergy z (loss C B n)) = -(C^2/8 * (B⁻¹ * mismatch z)) := by
  have he : (∑ i, mean (fun j => bit (z i ≠ z j))) = ((n:ℝ)+1) * mismatch z := by
    rw [mismatch,mean]
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  unfold pinEnergy
  rw [← average_sum (fun i k => -(loss C B n * bit (z i ≠ z k)))]
  simp only [← neg_mul,meanL,← mul_sum,he]
  unfold loss cell
  rw [mul_inv_rev]
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  field_simp

def within (d : E → Mark → V → ℤ) (x : Trace E n) (i : Fin (n+1)) :=
  pre (charge d) x i.val

theorem pin_eq (d : E → Mark → V → ℤ) (x : Trace E n) (B C J : ℝ) (k : Fin (n+1)) :
    pinned (charge d) (raw (rate C B J n)) (Real.exp (-loss C B n)) x k.val =
      amplitude (raw (rate C B J n)) x * Real.exp (pinEnergy (within d x) (loss C B n) k) := by
  rw [pinned,pinEnergy,Real.exp_sum]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases h : within d x i = within d x k
  · simp [stepWeight,bit,h,← show within d x k = pre (charge d) x k.val from rfl,
      ← show within d x i = pre (charge d) x i.val from rfl]
  rw [bit_true h,mul_one]
  unfold within at h
  simp [stepWeight,sub_eq_zero,h]

theorem weighted_anchor (d : E → Mark → V → ℤ) (x : Trace E n) {B : ℝ}
    (hb : 0 < B) (hc : 0 < C) (hj : 0 ≤ J) :
    amplitude (raw (rate C B J n)) x * Real.exp (-(C^2/8 * (B⁻¹ * mismatch (within d x)))) ≤
      anchored d C B J x := by
  simp only [anchored,pin_eq,meanL]
  rw [← pin_mean]
  exact mul_le_mul_of_nonneg_left (avg_exp _)
    (prod_nonneg fun i _ => raw_nn (mul_nonneg (mul_nonneg hj hc.le) (cell_pos hb n).le) _)

abbrev Record (E : Type) (B n : ℕ) := Fin B → Trace E n
abbrev Time (B n : ℕ) := Fin B × Fin (n+1)

def cumulative (d : E → Mark → V → ℤ) (x : Record E B n) (a : Time B n) : V → ℤ :=
  (∑ b, if b < a.1 then total (charge d) (x b) else 0) + within d (x a.1) a.2

def clockMass (C J : ℝ) (x : Record E B n) :=
  ∏ b, amplitude (raw (rate C B J n)) (x b)

def damped (d : E → Mark → V → ℤ) (w C J : ℝ) (t : Time B n → ℝ) (x : Record E B n) :=
  clockMass C J x * Real.exp (-influence w C t (cumulative d x))

omit [Fintype V] in
theorem mismatch_block (d : E → Mark → V → ℤ) (x : Record E B n) (b : Fin B) :
    mismatch (fun i => cumulative d x (b,i)) = mismatch (within d (x b)) := by
  simp only [mismatch,cumulative,ne_eq,add_right_inj]

theorem microscopic_pin [NeZero B] (hw : 0 < w) (hu : w < 1) {t : Time B n → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hc : 0 < C) (hj : 0 ≤ J)
    (d : E → Mark → V → ℤ) (x : Record E B n) :
    damped d w C J t x ≤ ∏ b, anchored d C B J (x b) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hn (y : Trace E n) : 0 ≤ amplitude (raw (rate C B J n)) y :=
    prod_nonneg fun i _ => raw_nn (mul_nonneg (mul_nonneg hj hc.le) (cell_pos hb n).le) _
  have hh := local_controls (C:=C) hw hu ht (cumulative d x)
  simp only [mismatch_block] at hh
  have hh' := Real.exp_le_exp.mpr (neg_le_neg hh)
  refine (mul_le_mul_of_nonneg_left hh' (show 0 ≤ clockMass C J x from
    prod_nonneg fun i _ => hn _)).trans ?_
  rw [clockMass,mean,Fintype.card_fin,mul_sum,mul_sum,← sum_neg_distrib,Real.exp_sum,
    ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (hn _) (Real.exp_pos _).le)
    (fun i _ => weighted_anchor d (x i) hb hc hj)

end Clock

end Phase
end Ohmic
