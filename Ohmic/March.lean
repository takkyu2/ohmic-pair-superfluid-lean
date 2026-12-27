module

public import Ohmic.TraceMarks

/-! Control of arbitrary slice separation by the cost of one step. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY
open Fock Finset


namespace RingChain

open Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {T : Mat D ℝ}

theorem at_zero (A B : Mat D ℝ) :
    cycleProd (fun i : Coord n => if i = 0 then B else A) = B * A ^ (n+3) := by
  let f := (fun i : Coord n => if i = 0 then B else A) ∘ zIndex n
  have h : (fun i : Fin (n+3) => f i.succ) = fun _ => A := by
    funext i
    simp [f,← ZMod.val_eq_zero]
  change (List.ofFn f).prod = _
  rw [List.ofFn_succ,h,List.prod_cons,List.ofFn_const,List.prod_replicate]
  simp [f,← ZMod.val_eq_zero]

theorem single (h : T.PosSemidef) (F : D → D → ℝ) :
    (∑ x : Coord n → D, loop T x * F (x (0-1)) (x 0)) =
    ∑ x, ∑ y, (T^(n+3)) x y * T x y * F x y := by
  have hq := congrArg Matrix.trace (at_zero (n:=n) T (times T F))
  rw [cycle_trace] at hq
  refine Eq.trans ?_ (hq.trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    have he : (∏ i : Coord n, if i = 0 then F (x (i-1)) (x i) else 1) =
        F (x (0-1)) (x 0) := by simp
    rw [← he,loop,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split <;> simp_all only [times,of_apply,mul_one]
  rw [trace]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [flip (h.pow _) y x]
  change T x y * F x y * _ = _
  ring

def difference (f : D → ℝ) (i : Coord n) (x : Coord n → D) := f (x i) - f (x (i-1))

omit [Fintype D] [DecidableEq D] in
theorem segment (f : D → ℝ) (i : Coord n) (x : Coord n → D) (m : ℕ) :
    f (x (i+(m : Coord n))) - f (x i) = ∑ l ∈ range m, difference f (i+(l : Coord n) + 1) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← ih,difference,add_sub_cancel_right,Nat.cast_succ,← add_assoc]
    ring

theorem linear_cost (h : T.PosSemidef) (f : D → ℝ) (i : Coord n) (m : ℕ) (hm : m ≤ side n) :
    (∑ x, loop T x * (f (x (i+(m : Coord n))) - f (x i))^2) ≤
      m * ∑ x : Coord n → D, loop T x * difference f 0 x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh : ∑ x, loop T x * ((f (x (i+(m : Coord n)))-f (x i)) * difference f (i+(m : Coord n)+1) x) ≤ 0 := by
      simp only [segment f i _ m,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_nonpos fun l hl => ?_
      refine opposite h (F := fun a b => f b - f a) (fun _ _ => by abel) (i+(l : Coord n)+1) (i+(m : Coord n)+1) ?_
      intro he
      have eq := add_left_cancel (add_right_cancel he)
      have hl' := mem_range.mp hl
      have ht := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (show l < side n by omega),
        ZMod.val_natCast_of_lt (show m < side n by omega)] at ht
      omega
    have he := shift T (i+(m : Coord n)+1) (fun x => difference f 0 x ^ 2)
    simp only [difference,zero_add,show (0:Coord n)-1+(i+(m : Coord n)+1)=i+(m : Coord n) by abel] at he
    have he' : (∑ x, loop T x * difference f (i+(m : Coord n)+1) x ^2) =
        ∑ x : Coord n → D, loop T x * difference f 0 x ^2 := by
      simpa only [difference,add_sub_cancel_right] using he
    have hx (x : Coord n → D) : loop T x * (f (x (i + ((m + 1 : ℕ) : Coord n))) - f (x i))^2 =
        loop T x * (f (x (i+(m : Coord n)))-f (x i))^2 + loop T x * difference f (i+(m : Coord n)+1) x ^2 +
        2*(loop T x * ((f (x (i+(m : Coord n)))-f (x i)) * difference f (i+(m : Coord n)+1) x)) := by
      rw [difference,add_sub_cancel_right,Nat.cast_succ,← add_assoc]
      ring
    simp only [hx,sum_add_distrib,← mul_sum,he']
    rw [Nat.cast_succ]
    linarith only [hh,ih (by omega)]

end RingChain

end Phase
end Ohmic
