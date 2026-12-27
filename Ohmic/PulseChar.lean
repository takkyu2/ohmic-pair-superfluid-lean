module

public import Ohmic.Delay

/-! The exact one-edge generating function before taking either limit. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {X : Type} [AddCommGroup X] [Fintype X] {B n : ℕ}

theorem sum_slice (u l : ℝ) (F : Word Slot n → ℂ) :
    ∑ x, (sliceCost u l x : ℂ) * F x = F (idle n) +
      ∑ p : Span n, (↑(u^2 * Real.exp (-(l * delay p))) : ℂ) *
        ∑ m : Mark, ∑ f : Bool, F (draw p m f) := by
  have h (x : Word Slot n) : (sliceCost u l x : ℂ) * F x =
      if simple x then (↑(u ^ marks x * Real.exp (-(l * duration x))) : ℂ) * F x else 0 := by
    by_cases hx : simple x <;> simp [sliceCost,hx]
  simp only [h]
  rw [simple_sum (fun x => (↑(u ^ marks x * Real.exp (-(l * duration x))) : ℂ) * F x)]
  have h₁ : marks (idle n) = 0 := marks_nil.mpr (fun _ => rfl)
  simp only [duration_idle,h₁,pow_zero,mul_zero,neg_zero,Real.exp_zero,one_mul,
    Complex.ofReal_one,marks_draw,duration_draw,mul_sum]

theorem spin_sum (χ : Ch X) (x : X) (s : Bool) (p : Span n) :
    ∑ m : Mark, ∑ f : Bool, (χ ^ total (markCharge (hop s)) (draw p m f)) x =
      ↑(4+4*cs χ x) := by
  have he (m : Mark) : ∑ f : Bool, (χ ^ total (markCharge (hop s)) (draw p m f)) x =
      (χ ^ orient m.2) x + 1 := by
    simp [draw_total,mate_hop,one_apply]
  simp only [he,Mark,Fintype.sum_prod_type,Fintype.sum_bool,orient,ite_true,Bool.false_eq_true,
    ite_false,zpow_neg,zpow_one,AddChar.inv_apply,AddChar.map_neg_eq_conj,cs]
  apply Complex.ext <;> simp
  ring

theorem slice_char (u l : ℝ) (χ : Ch X) (x : X) (s : Bool) :
    ∑ y : Word Slot n, (sliceCost u l y : ℂ) * (χ ^ total (markCharge (hop s)) y) x =
      ↑(1 + geom u l n * (4+4*cs χ x)) := by
  rw [sum_slice u l (fun y => (χ ^ total (markCharge (hop s)) y) x)]
  have he : total (markCharge (hop s)) (idle n) = 0 := by simp [total,idle,markCharge]
  simp only [spin_sum,he,zpow_zero,one_apply,geom,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_sum,sum_mul]

omit [Fintype X] in
theorem pow_char (χ : Ch X) (x : X) (u : Fin B → ℤ) :
    (χ ^ ∑ i, u i) x = ∏ i, (χ ^ u i) x := by
  have he (s : Finset (Fin B)) : χ ^ ∑ i ∈ s, u i = ∏ i ∈ s, χ ^ u i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,zpow_add,ih]
  rw [← _root_.prod_apply,he]

theorem pulses_char (u l : ℝ) (χ : Ch X) (x : X) (s : Bool) :
    ∑ y : Stream B n, (pulses u l y : ℂ) * (χ ^ flux s y) x =
      (↑(1 + geom u l n * (4+4*cs χ x)) : ℂ) ^ B := by
  simp only [pulses,flux,Complex.ofReal_prod,pow_char,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin B) (z : Word Slot n) =>
    (sliceCost u l z : ℂ) * (χ ^ total (markCharge (hop s)) z) x)]
  simp only [slice_char,prod_const,card_univ,Fintype.card_fin]

theorem pulses_mass (u l : ℝ) :
    ∑ y : Stream B n, pulses u l y = (1 + 8*geom u l n)^B := by
  have h := pulses_char (B:=B) (n:=n) u l (root 0) 0 true
  have he : (4+4*cs (root 0) 0) = 8 := by norm_num [cs,AddChar.map_zero_eq_one]
  simp only [he,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_sum,mul_comm _ (8:ℝ)] at h
  exact_mod_cast h

end Clock

end Phase
end Ohmic
