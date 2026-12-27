module

public import Ohmic.High
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The four single-hop marks on an edge. Simultaneous marks on different edges are allowed. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

/-- A mark records the species and the orientation, in that order.
No pair displacement is an elementary mark. -/
abbrev Mark := Bool × Bool
abbrev Tick (E : Type) := E → Option Mark
abbrev Trace (E : Type) (n : ℕ) := Word (Tick E) n

variable {E G : Type} [Fintype E] [AddCommGroup G] {n : ℕ}

def deg (m : Option Mark) : ℕ := if m = none then 0 else 1

def size (x : Tick E) : ℕ := ∑ e, deg (x e)

def number (x : Trace E n) : ℕ := ∑ i, size (x i)

def markCharge (d : Mark → G) (a : Option Mark) := a.elim 0 d

def charge (d : E → Mark → G) (x : Tick E) := ∑ e, markCharge (d e) (x e)

def raw (s : ℝ) (x : Tick E) := s ^ size x

theorem weight_trace (s : ℝ) (x : Trace E n) : amplitude (raw s) x = s ^ number x := by
  simp only [amplitude,raw,number,Finset.prod_pow_eq_pow_sum]

theorem raw_mass (s : ℝ) : ∑ x : Tick E, raw s x = (1+4*s)^(Fintype.card E) := by
  have hh : ∑ i : Option Mark, s ^ deg i = 1+4*s := by
    simp [Fintype.sum_option,deg]
  simp only [raw,size,← Finset.prod_pow_eq_pow_sum,← Fintype.prod_sum (fun (_ : E) i => s ^ deg i),
    hh,prod_const,card_univ]

theorem size_zero (x : Tick E) : size x = 0 ↔ x = (fun _ => none) := by
  simp [size,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),deg,funext_iff]

theorem charge_zero {x : Tick E} (hx : size x = 0) (d : E → Mark → G) :
    charge d x = 0 := by simp [(size_zero _).mp hx,charge,markCharge]

theorem charge_one {x : Tick E} (hx : size x = 1) {d : E → Mark → G}
    (hd : ∀ e a, d e a ≠ 0) : charge d x ≠ 0 := by
  classical
  have he : ∃ i, x i ≠ none := by
    by_contra! hn
    rw [(size_zero x).mpr (funext hn)] at hx
    contradiction
  obtain ⟨i,hi⟩ := he
  rw [size,← add_sum_erase _ _ (mem_univ i),show deg (x i) = 1 by simp [deg,hi]] at hx
  have hz : ∑ j ∈ univ.erase i, deg (x j) = 0 := by omega
  rw [charge,← add_sum_erase _ _ (mem_univ i),sum_eq_zero]
  · cases hm : x i with
    | none => contradiction
    | some m => simpa [markCharge] using hd i m
  intro j hj
  have hj' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j hj
  simp [deg] at hj'
  simp [hj',markCharge]

theorem tail_tick {s w : ℝ} (hs : 0 ≤ s) (hw : 0 < w) (hu : s ≤ w)
    (hm : 4*w*Fintype.card E ≤ 1) (k : ℕ) :
    ∑ x : Tick E, raw s x * bit (k ≤ size x) ≤ (s/w)^k * 3 := by
  have hr := Real.add_one_le_exp (4*w)
  have ht : ∑ x : Tick E, raw w x ≤ 3 := by
    rw [raw_mass]
    refine (pow_le_pow_left₀ (by positivity) (by linarith only [hr] :
      1+4*w ≤ Real.exp (4*w)) (Fintype.card E)).trans ?_
    rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr (by linarith only [hm] :
      (Fintype.card E:ℝ)*(4*w) ≤ 1)).trans Real.exp_one_lt_three.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg (div_nonneg hs hw.le) k))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : k ≤ size x
  · rw [bit_true hx,mul_one,raw,raw]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (div_nonneg hs hw.le) ((div_le_one hw).mpr hu) hx)
      (pow_nonneg hw.le _))
    rw [← mul_pow,div_mul_cancel₀ _ hw.ne']
  rw [bit_false hx,mul_zero,raw]
  positivity

end Clock

end Phase
end Ohmic
