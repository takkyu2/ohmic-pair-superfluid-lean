module

public import Ohmic.Insertion

/-! Schur product over a cross-section. A signed linear combination costs its squared Euclidean norm. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Slice
open scoped ComplexConjugate

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] [DecidableEq I]
variable (s : Scale) (χ : Ch X) (a : ℂ)

def links (x y : I → X) := ∏ i, bond s.w χ (x i-y i)

def extended (x y : (I → X) × I) :=
  ∏ i, marked s χ a (x.1 i,decide (i=x.2)) (y.1 i,decide (i=y.2))

omit [DecidableEq I] in
theorem links_pos (x y : I → X) : 0 < links s χ x y := prod_pos fun _ _ => s.positive χ _

omit [DecidableEq I] in
theorem links_psd : PSD (links (I:=I) s χ) := by
  have h := (marked_pos s χ 1).pull (fun x : X => (x,false))
  simp [marked,value,factor] at h
  exact gram_prod _ (A:=fun (i : I) (x y : I → X) => bond s.w χ (x i - y i))
    (fun i _ => h.pull (fun x : I → X => x i))

theorem ext_psd : PSD (extended (I:=I) s χ a) :=
  gram_prod _ (A:=fun (i : I) (x y : (I → X) × I) => marked s χ a (x.1 i,decide (i=x.2)) (y.1 i,decide (i=y.2)))
    (fun i _ => (marked_pos s χ a).pull (fun x : (I → X) × I => (x.1 i,decide (i=x.2))))

def inc (x y : I → X) (i : I) := spin χ a (y i) - spin χ a (x i)

theorem ext_off (x y : I → X) (i j : I) (hne : i ≠ j) :
    extended s χ a (x,i) (y,j) = (inc χ a x y i * -inc χ a x y j) * links s χ x y := by
  let r := fun k => if k = i then inc χ a x y i else 1
  let u := fun k => if k = j then -inc χ a x y j else 1
  have hr : (∏ k, r k) = inc χ a x y i := by simp [r]
  have hu : (∏ k, u k) = -inc χ a x y j := by simp [u]
  rw [← hr,← hu,links,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    simp only [decide_true,decide_eq_false hne,marked,r,u,ite_true,ite_eq_right hne,mul_one,off]
    rfl
  by_cases hj : k = j
  · subst k
    simp only [decide_true,decide_eq_false hk,marked,r,u,ite_true,ite_eq_right hk,one_mul,other,
      inc,neg_sub]
  simp [hk,hj,marked,r,u,factor,value]

theorem ext_diag (ha : ‖a‖ = 1) (x y : I → X) (i : I) :
    extended s χ a (x,i) (y,i) ≤ (slack - (inc χ a x y i)^2) * links s χ x y := by
  let r := (2+slack)*cs χ (x i-y i)-2
  apply le_trans (b := r * links s χ x y) _ (mul_le_mul_of_nonneg_right
    (deficit χ a ha _ _) (links_pos _ _ _ _).le)
  apply le_of_eq
  have hr : (∏ k : I, if k = i then r else 1) = r := by simp
  conv_rhs => lhs; rw [← hr]
  rw [links,← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    simp only [marked,ite_true,decide_true,diag χ a ha,r]
  simp [hk,marked,factor,value]

def linear (c : I → ℝ) (x : I → X) := ∑ i, c i * spin χ a (x i)

theorem slab (ha : ‖a‖ = 1) (x y : I → X) (c : I → ℝ) :
    (∑ i, ∑ j, c i * (c j * extended s χ a (x,i) (y,j))) ≤
    (slack*(∑ i, c i^2) - (linear χ a c y - linear χ a c x)^2) * links s χ x y := by
  have he : linear χ a c y - linear χ a c x = ∑ i, c i * inc χ a x y i := by
    simp [linear,inc,mul_sub,sum_sub_distrib]
  rw [he,sq,sum_mul_sum,mul_sum,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have he : (∑ j, if i = j then slack * c i ^ 2 else 0) = slack * c i ^ 2 := by simp
  rw [← he,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    linarith only [mul_le_mul_of_nonneg_left (ext_diag s χ a ha x y i) (sq_nonneg (c i))]
  rw [ite_eq_right h,ext_off _ _ _ _ _ _ _ h]
  exact le_of_eq (by ring)

end Slice

end Phase
end Ohmic
