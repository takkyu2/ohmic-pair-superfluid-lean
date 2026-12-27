module

public import Ohmic.Block

/-! Evaluation of the marked bond and its diagonal correction. -/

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

variable {X : Type} [AddCommGroup X] [Fintype X] (s : Scale) (χ : Ch X) (a : ℂ)

def factor (u : ℂ) (i j : Bool) : ℂ :=
  if i then (if j then 1-2*u+(1+(slack:ℂ))*u^2 else u-1) else
    (if j then u-1 else 1)

def marked (x y : X × Bool) :=
  (factor (χ (x.1-y.1)) x.2 y.2 * (value χ a x * conj (value χ a y))).re *
    bond s.w χ (x.1-y.1)

theorem sum_coeff (x : X) (i k : Bool) :
    HasSum (fun j : ℤ => (coeff s.w j i k:ℂ)*(χ^j) x)
      (↑(bond s.w χ x) * factor (χ x) i k) := by
  have h := bond_expansion s.wt s.sym χ x
  have h₁ := shifted s χ x 1
  have h₂ := shifted s χ x 2
  rw [zpow_one] at h₁
  rw [show (2:ℤ) = ↑(2:ℕ) from rfl,zpow_natCast,_root_.pow_apply] at h₂
  have hm : HasSum (fun j : ℤ => (↑(s.w (j-1) - s.w j):ℂ)*(χ^j) x)
      (↑(bond s.w χ x) * (χ x-1)) := by
    rw [mul_sub,mul_one]
    refine (h₁.sub h).congr_fun fun j => ?_
    rw [Complex.ofReal_sub,sub_mul]
  cases i <;> cases k <;> simp only [factor,coeff,block,Bool.false_eq_true,ite_true,
    ite_false,mul_one]
  · exact h
  · exact hm
  · exact hm
  rw [show (bond s.w χ x:ℂ) * (1-2*χ x+(1+(slack:ℂ))*χ x ^ 2) =
      ↑(bond s.w χ x) - 2 * (↑(bond s.w χ x) * χ x) +
        (1+(slack:ℂ)) * (↑(bond s.w χ x)*χ x^2) by ring]
  refine ((h.sub (h₁.mul_left 2)).add (h₂.mul_left (1+(slack:ℂ)))).congr_fun fun j => ?_
  push_cast
  ring

theorem marked_pos : PSD (marked s χ a) := by
  refine gram_sum (A := fun j x y => (piece s.w χ a j x y).re)
    (fun j => piece_pos s.good.gentle χ a j) fun x y => ?_
  have h := (sum_coeff s χ (x.1-y.1) x.2 y.2).mul_right (value χ a x * conj (value χ a y))
  rw [mul_assoc] at h
  simpa [Function.comp_def,Complex.re_ofReal_mul,mul_comm (bond _ _ _),marked,piece]
    using h.map Complex.reCLM.toAddMonoidHom Complex.continuous_re

theorem unit_mul (x : X) : χ x * conj (χ x) = 1 := by
  rw [Complex.mul_conj',AddChar.norm_apply]; norm_num

theorem off (x y : X) :
    (factor (χ (x-y)) true false * (value χ a (x,true) * conj (value χ a (y,false)))).re =
      (a * conj (χ y)).re - (a * conj (χ x)).re := by
  simp only [factor,value,Bool.false_eq_true,ite_true,ite_false,map_one,mul_one,
    sub_eq_add_neg x,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,← Complex.sub_re]
  congr 1
  linear_combination a * conj (χ y) * unit_mul χ x

theorem diag (ha : ‖a‖ = 1) (x y : X) :
    (factor (χ (x-y)) true true * (value χ a (x,true) * conj (value χ a (y,true)))).re =
    (2+slack) * cs χ (x-y) - 2 := by
  have hm : value χ a (x,true) * conj (value χ a (y,true)) = conj (χ (x-y)) := by
    simp only [value,ite_true,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul]
    have H : a * conj a = 1 := by rw [Complex.mul_conj',ha]; norm_num
    linear_combination conj (χ x) * conj (conj (χ y)) * H
  rw [hm]
  let u := χ (x-y)
  have he : factor u true true * conj u = conj u - 2 + (1+(slack:ℂ)) * u := by
    simp only [factor,ite_true]
    linear_combination (-2+(1+(slack:ℂ))*u) * unit_mul χ (x-y)
  rw [he]
  simp [Complex.mul_re,cs,u]; ring


def spin (χ : Ch X) (a : ℂ) (x : X) := (a * conj (χ x)).re

theorem other (x y : X) :
    (factor (χ (x-y)) false true * (value χ a (x,false) * conj (value χ a (y,true)))).re =
      spin χ a x - spin χ a y := by
  unfold spin
  rw [← off χ a y x]
  conv_lhs => rw [← Complex.conj_re]
  rw [map_mul,map_mul,starRingEnd_self_apply,mul_comm (conj (value _ _ _))]
  simp only [factor,ite_true,Bool.false_eq_true,ite_false,map_sub,map_one,
    ← AddChar.map_neg_eq_conj,neg_sub]

theorem deficit (ha : ‖a‖ = 1) (x y : X) :
    (2+slack) * cs χ (x-y) - 2 ≤ slack - (spin χ a y - spin χ a x)^2 := by
  have hh := Complex.sq_norm_sub_sq_re (a * conj (χ y - χ x))
  rw [norm_mul,ha,one_mul,RCLike.norm_conj,Complex.sq_norm,Complex.normSq_apply,map_sub,
    mul_sub,Complex.sub_re] at hh
  have hu (z : X) : (χ z).re*(χ z).re + (χ z).im*(χ z).im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,AddChar.norm_apply,one_pow]
  have hd : cs χ (x-y) = (χ x).re*(χ y).re + (χ x).im*(χ y).im := by
    simp [cs,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,Complex.mul_re]
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cs_abs χ (x-y))) slack_pos.le
  rw [hd] at h ⊢
  rw [Complex.sub_re,Complex.sub_im] at hh
  unfold spin
  linarith [sq_nonneg (a * conj (χ y) - a * conj (χ x)).im,hu x,hu y]

end Slice

end Phase
end Ohmic
