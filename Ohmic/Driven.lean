module

public import Ohmic.Arrows

/-! The open and unrestricted pinning estimates for a microscopic one-hop process. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {E G : Type} [Fintype E] [AddCommGroup G] {C B T J s : ℝ} {n : ℕ}
    {d : E → Mark → G}

theorem raw_nn (hs : 0 ≤ s) (x : Tick E) : 0 ≤ raw s x := pow_nonneg hs _

theorem raw_hit (hs : 0 ≤ s) (d : E → Mark → G) :
    ∑ x : Tick E, raw s x * bit (charge d x ≠ 0) ≤ ∑ x : Tick E, raw s x * bit (1 ≤ size x) :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (bit_mono fun hx => Nat.one_le_iff_ne_zero.mpr (fun h => hx (charge_zero h d))) (raw_nn hs x)

theorem raw_stay (hs : 0 ≤ s) (hd : ∀ e a, d e a ≠ 0) :
    ∑ x : Tick E, raw s x * bit (charge d x = 0) ≤ 1 + ∑ x : Tick E, raw s x * bit (2 ≤ size x) := by
  have he : (1:ℝ) = ∑ x : Tick E, bit (x = fun _ => none) := by
    rw [sum_eq_single (fun _ => none)]
    · exact (bit_true rfl).symm
    · exact fun _ _ h => bit_false h
    simp
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hz : size x = 0
  · rw [bit_true ((size_zero x).mp hz),bit_true (charge_zero hz d),raw,hz]
    norm_num [bit]
  rw [bit_false (mt (size_zero x).mpr hz),zero_add]
  refine mul_le_mul_of_nonneg_left (bit_mono fun hm => ?_) (raw_nn hs x)
  have hn : size x ≠ 1 := fun he' => charge_one he' hd hm
  omega

/-- J is the normalized hopping scale. T may be chosen uniformly for all
local diagrams with at most T/(12 J) distinct edges, including parallel ones. -/
theorem driven (h : Regime C B T n) (ht : 0 < T) (hj : 0 < J)
    (hm : 12 * (Fintype.card E:ℝ) * J ≤ T) (hd : ∀ e a, d e a ≠ 0) :
    Rates (charge d) (raw (rate C B J n)) (Real.exp (-loss C B n))
      (rate C B T n) (rate C B T n ^ 2) (endPrice C T) := by
  let s := rate C B J n
  let w := 3*J/T
  have hs : 0 ≤ s := mul_nonneg (mul_nonneg hj.le h.c.le) (cell_pos h.b n).le
  have hw : 0 < w := by unfold w; positivity
  have he : s/w*3 = rate C B T n := by
    unfold s w rate
    field_simp
  have hu : s ≤ w := by
    apply (div_le_one hw).mp
    linarith [h.ub]
  have hv : 4*w*Fintype.card E ≤ 1 := by
    unfold w
    field_simp
    linarith only [hm]
  apply h.rates (raw_nn hs)
  · exact (raw_hit hs d).trans ((tail_tick hs hw hu hv 1).trans_eq (by rw [pow_one,he]))
  refine (raw_stay hs hd).trans (add_le_add le_rfl ((tail_tick hs hw hu hv 2).trans ?_))
  rw [← he]
  nlinarith [sq_nonneg (s / w)]

variable [DecidableEq G]

/-- A uniform pin has exactly the normalization of one time average. -/
def anchored (D : E → Mark → G) (C B J : ℝ) (x : Trace E n) :=
  mean (fun i : Fin (n+1) => pinned (charge D) (raw (rate C B J n))
    (Real.exp (-loss C B n)) x i.val)

theorem anchor_nn (h : Regime C B T n) (hj : 0 ≤ J) (x : Trace E n) :
    0 ≤ anchored d C B J x :=
  mean_lower fun _ => pinned_nn (raw_nn (mul_nonneg (mul_nonneg hj h.c.le)
    (cell_pos h.b _).le)) (Real.exp_pos _).le _ _

theorem average_sum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    ∑ x, mean (f x) = mean (fun y => ∑ x, f x y) := by
  simp only [mean,← mul_sum]
  rw [sum_comm]

def fullCost (C B T : ℝ) := massPrice B T * (1 + endPrice C T) ^ 2
def openCost (C B T : ℝ) := massPrice B T * (2 * endPrice C T + endPrice C T ^ 2)

theorem anchored_sum (h : Regime C B T n) (ht : 0 < T) (hj : 0 < J)
    (hm : 12 * (Fintype.card E:ℝ) * J ≤ T) (hd : ∀ e a, d e a ≠ 0) :
    ∑ x : Trace E n, anchored d C B J x ≤ fullCost C B T := by
  unfold anchored
  rw [average_sum]
  have hs (i : Fin (n+1)) := (driven h ht hj hm hd).all (Nat.lt_succ_iff.mp i.isLt)
  refine (mean_mono hs).trans ?_
  rw [mean_const]
  exact mul_le_mul_of_nonneg_right h.price (sq_nonneg _)

theorem anchored_open (h : Regime C B T n) (ht : 0 < T) (hj : 0 < J)
    (hm : 12 * (Fintype.card E:ℝ) * J ≤ T) (hd : ∀ e a, d e a ≠ 0) :
    ∑ x : Trace E n, anchored d C B J x * bit (total (charge d) x ≠ 0) ≤ openCost C B T := by
  simp only [anchored,← meanR]
  rw [average_sum]
  have hs (i : Fin (n+1)) := (driven h ht hj hm hd).unmatched (Nat.lt_succ_iff.mp i.isLt)
  have := h.ep
  refine (mean_mono hs).trans ?_
  rw [mean_const]
  exact mul_le_mul_of_nonneg_right h.price (add_nonneg (mul_nonneg (by norm_num) h.ep) (sq_nonneg _))

end Clock

end Phase
end Ohmic
