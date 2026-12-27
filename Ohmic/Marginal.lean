module

public import Ohmic.Hidden

/-! Eliminating the auxiliary randomization recovers exactly the original single-hop law. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {b n : ℕ} (J : ℝ)

theorem uniform_mass (B : ℕ) : (Fintype.card (Order B):ℝ) * (2 * uniform B) = 1 := by
  rw [← mul_assoc,uniform,mul_inv_cancel₀ (by positivity)]

theorem hidden_sum (b n : ℕ) (F : Tape b n → ℝ) :
    ∑ z : Hidden b n, liftRaw b J z * F z.2.2 = ∑ y, bare b J y * F y := by
  simp only [Fintype.sum_prod_type,liftRaw,mul_assoc,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_bool,Nat.cast_ofNat]
  linear_combination (∑ y, bare b J y * F y) * (uniform_mass (bins b))

namespace Recipe

variable (p : Recipe) (S : Finset (Fin (bins b)))

theorem roll_bare (τ : Order (bins b)) (y : Tape b n) :
    bare b J (p.roll τ y) = bare b J y := by
  simp only [bare_eq,roll]
  split <;> simp only [visits_shuffle]

theorem back_sum (F : Tape b n → ℝ) :
    ∑ y, bare b J y * F (back y) = ∑ y, bare b J y * F y := by
  refine Eq.trans ?_ (Equiv.sum_comp (reverse (bins b) n) (fun y => bare b J y * F y))
  exact sum_congr rfl fun y _ => by simp [bare_eq,reverse,reverse_visits]

theorem arrange_sum (F : Tape b n → ℝ) :
    ∑ τ, ∑ y, bare b J y * F (p.arrange S τ y) =
      (Fintype.card (Order (bins b)):ℝ) * ∑ y, bare b J y * F y := by
  have h₁ (y : Tape b n) :
      ∑ τ, bare b J y * F (p.arrange S τ y) = ∑ τ, bare b J y * F (p.roll τ y) :=
    Equiv.sum_comp (beforeOrder (route (used y) S)) (fun τ => bare b J y * F (p.roll τ y))
  have h₂ (τ : Order (bins b)) :
      ∑ y, bare b J y * F (p.roll τ y) = ∑ y, bare b J y * F y := by
    refine Eq.trans ?_ (Equiv.sum_comp (p.rollEquiv n τ) (fun y => bare b J y * F y))
    exact sum_congr rfl fun y _ => by simp only [rollEquiv,Equiv.coe_fn_mk,p.roll_bare]
  rw [sum_comm]
  simp only [h₁]
  rw [sum_comm]
  simp only [h₂,sum_const,card_univ,nsmul_eq_mul]

theorem raw_sum (F : Tape b n → ℝ) :
    ∑ z : Hidden b n, liftRaw b J z * F (p.reveal S z) = ∑ y, bare b J y * F y := by
  have h₁ : ∑ τ, ∑ y, bare b J y * F (back (p.arrange S (flipOrder τ) y)) =
      (Fintype.card (Order (bins b)):ℝ) * ∑ y, bare b J y * F y := by
    refine (Equiv.sum_comp (post (reflect (bins b)))
      (fun τ => ∑ y, bare b J y * F (back (p.arrange S τ y)))).trans ?_
    rw [p.arrange_sum J S (fun y => F (back y)),back_sum]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,liftRaw,reveal,Bool.false_eq_true,ite_false,
    ite_true,mul_assoc,← mul_sum,h₁,p.arrange_sum]
  linear_combination (∑ y, bare b J y * F y) * (uniform_mass (bins b))

theorem raw_eq (y : Tape b n) :
    ∑ z, liftRaw b J z * bit (p.reveal S z = y) = bare b J y := by
  rw [p.raw_sum J S (fun x => bit (x = y))]
  simp [bit]

variable (n : ℕ) (η θ : ℝ)

theorem machine_mass :
    normalizer (p.machine S n J η θ).p (p.machine S n J η θ).g =
      ∑ y : Tape b n, bare b J y * p.amplitude b y ^ 2 :=
  hidden_sum J _ _ (fun y => p.amplitude b y ^ 2)

end Recipe

end Clock

end Phase
end Ohmic
