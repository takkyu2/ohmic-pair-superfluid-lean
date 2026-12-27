module

public import Ohmic.Averages

/-! Common and relative winding. Spread the seam twist over parallel bonds using conservation. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [DecidableEq I] {n : ℕ} {b : E → V × V} {dir : E → I} {π : I → V → Coord n}
    {z : Current E}

def wind (s : Bool) (a : E → ℤ) (z : Current E) := tally a (axial s z)

def W (s : Bool) (a : E → ℤ) (z : Current E) : ℝ := wind s a z

def strip (dir : E → I) (i : I) (e : E) := bit (dir e = i)

omit [DecidableEq E] in
theorem wind_true (a : E → ℤ) (z : Current E) : wind true a z = together a z := by
  simp [wind,together,tally,axial,channel,orient,add_mul,sum_add_distrib]

omit [DecidableEq E] in
theorem wind_false (a : E → ℤ) (z : Current E) : wind false a z = opposite a z := by
  rw [opposite_eq]
  simp [wind,axial,channel,orient,relative,tally,sub_eq_add_neg]

omit [DecidableEq E] in
theorem W_eq (s : Bool) (a : E → ℤ) (z : Current E) :
    W s a z = work s (fun e => (a e:ℝ)) z := by
  simp only [W,wind,tally,Int.cast_sum,Int.cast_mul,work]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem W_test (s : Bool) (a : E → ℤ) : observable (W s a) := by
  refine ⟨1,Real.exp (2 * ∑ e, |(a e:ℝ)|),zero_le_one,(Real.exp_pos _).le,fun y => ?_⟩
  rw [one_mul,← Real.exp_nat_mul,W_eq]
  exact (work_bound s _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

omit [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem Axes.equivalent (h : Axes n b dir π) (i : I) (e : E) :
    gradient b (fun v => ((π i v).val:ℝ)) e =
      (QXY.side n:ℝ) * seamAt b dir π i e - strip dir i e := by
  have hh := h.rise i e
  by_cases hi : i = dir e
  · rw [ite_eq_left hi,sub_eq_iff_eq_add,add_comm] at hh
    simp only [gradient,hh,plus_one_val,seamAt,hi.symm,true_and,
      last_coord,strip,bit,ite_true]
    split
    · next h₀ => push_cast; exact_mod_cast (by omega : (π i (b e).1).val - (0:ℤ) =
        (QXY.side n:ℤ) * 1 - 1)
    push_cast
    ring
  rw [ite_eq_right hi,sub_eq_zero] at hh
  simp [gradient,hh,seamAt,strip,bit,Ne.symm hi]

omit [DecidableEq E] in
theorem Axes.spread (h : Axes n b dir π) (s : Bool) (i : I)
    (hz : balance (flowCharge b) z = 0) :
    work s (strip dir i) z = (QXY.side n:ℝ) * W s (seamAt b dir π i) z := by
  have hg := closed_work hz s (fun v => ((π i v).val:ℝ))
  rw [W_eq,work,work,mul_sum]
  simp only [work,h.equivalent i,sub_mul,sum_sub_distrib,mul_assoc] at hg
  exact (sub_eq_zero.mp hg).symm

end Clock.Dyson

end Phase
end Ohmic
