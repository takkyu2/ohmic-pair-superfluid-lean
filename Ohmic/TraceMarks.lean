module

public import Ohmic.Cycle

/-! An antisymmetric insertion has nonpositive correlation with every distinct translate. -/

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

omit [Fintype D] [DecidableEq D] in
theorem flip (h : T.PosSemidef) (x y : D) : T x y = T y x := by
  simpa using congrFun (congrFun h.isHermitian.eq y) x

omit [DecidableEq D] in
theorem positive_product {A B : Mat D ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  have h := (ha.hadamard hb.transpose).dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  simpa [trace,Matrix.mul_apply,dotProduct,Matrix.mulVec] using h

theorem skew_trace (h : T.PosSemidef) {B : Mat D ℝ}
    (hb : B.conjTranspose = -B) (m l : ℕ) :
    (T^m * B * T^l * B).trace ≤ 0 := by
  have he := positive_product (h.pow m) ((h.pow l).mul_mul_conjTranspose_same B)
  rw [hb,mul_neg,mul_neg,trace_neg] at he
  simpa [Matrix.mul_assoc] using he

def loop (T : Mat D ℝ) (x : Coord n → D) := ∏ i, T (x (i-1)) (x i)

def times (T : Mat D ℝ) (F : D → D → ℝ) : Mat D ℝ :=
  Matrix.of fun i j => T i j * F i j

omit [DecidableEq D] in
theorem shift (T : Mat D ℝ) (i : Coord n) (F : (Coord n → D) → ℝ) :
    (∑ x, loop T x * F (fun j => x (j+i))) = ∑ x, loop T x * F x := by
  refine Fintype.sum_equiv ((Equiv.addRight i).symm.arrowCongr (Equiv.refl D)) _ _ fun x => ?_
  refine congrArg (· * F (fun j => x (j+i))) ?_
  symm
  refine Fintype.prod_equiv (Equiv.addRight i) _ _ fun j => ?_
  change T (x (j-1+i)) (x (j+i)) = T (x (j+i-1)) (x (j+i))
  rw [show j-1+i = j+i-1 by abel]

theorem opposite (h : T.PosSemidef) {F : D → D → ℝ}
    (hf : ∀ a b, F a b = -F b a) (i j : Coord n) (hij : i ≠ j) :
    (∑ x, loop T x * (F (x (i-1)) (x i) * F (x (j-1)) (x j))) ≤ 0 := by
  have ht : j-i ≠ 0 := sub_ne_zero.mpr hij.symm
  let f := fun z : Coord n => if z = 0 then times T F else
    if z = j-i then times T F else T
  have hb : (times T F).conjTranspose = -(times T F) := by
    ext x y
    simp only [conjTranspose_apply,star_trivial,Matrix.neg_apply,times,of_apply,flip h y x,
      hf y x,mul_neg]
  have hh := cycle_pair ht f (times T F) (times T F) T (fun _ => rfl)
  rw [cycle_trace] at hh
  suffices h0 : (∑ x, loop T x * (F (x (0-1)) (x 0) * F (x (j-i-1)) (x (j-i)))) ≤ 0 by
    rw [← shift T i] at h0
    simpa only [zero_add,sub_add_cancel,show j-i-1+i = j-1 by abel,show (0:Coord n)-1+i=i-1 by abel] using h0
  apply le_trans (b := (∑ x : Coord n → D, ∏ k, f k (x (k-1)) (x k))) _
    (hh.trans_le (skew_trace h hb _ _))
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  have e (l : Coord n) : (∏ k, if k=l then F (x (k-1)) (x k) else 1) =
      F (x (l-1)) (x l) := by simp
  rw [← e 0,← e (j-i),loop,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk,f,ht.symm,times]
  by_cases ht' : k = j-i <;> simp [f,hk,ht',ht,times]

end RingChain

end Phase
end Ohmic
