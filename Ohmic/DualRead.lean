module

public import Ohmic.UniformShadow

/-! Charged phases become a single exact pair phase at each fixed auxiliary shadow. -/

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

variable {E V X : Type} [AddCommGroup X] [Fintype X]
    {b n : ℕ} {p : Recipe}

def spinPhase (ξ ζ : Ch X) (y : Tape b n) := ξ ^ flux true y * ζ ^ flux false y

def Recipe.dualRead (p : Recipe) (S : Finset (Fin (bins b))) (ξ ζ : E → Ch X) (e : E)
    (z : Hidden b n) := spinPhase (ξ e) (ζ e) (p.reveal S z)

omit [Fintype X] in
theorem spinPhase_reverse (ξ ζ : Ch X) (y : Tape b n) :
    spinPhase ξ ζ (back y) = (spinPhase ξ ζ y)⁻¹ := by
  simp only [spinPhase,reverse_flux,zpow_neg,mul_inv]

theorem Recipe.reflects (p : Recipe) (S : Finset (Fin (bins b))) (ξ ζ : E → Ch X)
    (n : ℕ) (J η θ : ℝ) :
    Reflection (p.machine S n J η θ) (backwards b n) (p.dualRead S ξ ζ) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun z y => disjoint_rev S z.2.1 y.2.1,?_⟩
  intro e z x
  rw [Recipe.dualRead,p.reveal_undo,spinPhase_reverse,AddChar.inv_apply,AddChar.map_neg_eq_conj]
  rfl

namespace Recipe

variable (p : Recipe) (S : Finset (Fin (bins b))) (ξ ζ : Ch X)

theorem response_inv (x : X) : p.response (ξ⁻¹) x = p.response ξ x := by
  simp only [response,bond,cs,inv_zpow,AddChar.inv_apply,AddChar.map_neg_eq_conj,Complex.conj_re]

omit [Fintype X] in
theorem reveal_phase {z : Hidden b n} (h : p.accepts z.2.2) :
    spinPhase ξ ζ (p.reveal S z) =
      (if z.1 then (ξ*ζ)⁻¹ else ξ*ζ) ^ flux true z.2.2 := by
  have he := sub_eq_zero.mp h.balanced
  simp only [spinPhase,p.reveal_flux,he,← mul_zpow]
  split <;> simp only [inv_zpow,zpow_neg]

variable {p} (h : p.Valid b n)
include h

theorem Valid.transform (hr : readsResidues p.k (ξ*ζ)) (x : X) (c : Bool)
    (τ : Order (bins b)) :
    ∑ y : Tape b n, ↑(bare b p.J y * p.amplitude b y ^ 2) *
      spinPhase ξ ζ (p.reveal S (c,τ,y)) x =
      (p.response (ξ*ζ) x:ℂ) * ↑(∑ y : Tape b n, bare b p.J y * p.amplitude b y ^ 2) := by
  let χ := if c then (ξ*ζ)⁻¹ else ξ*ζ
  have hh : readsResidues p.k χ := by unfold χ; split; exact hr.inv; exact hr
  have he : p.response χ x = p.response (ξ*ζ) x := by
    unfold χ
    split
    · exact p.response_inv _ _
    rfl
  rw [← he,← h.response_eq χ hh x]
  refine sum_congr rfl fun y _ => ?_
  rcases (h.amplitude_nn y).eq_or_lt with hy|hy
  · simp [← hy]
  rw [p.reveal_phase S ξ ζ (z:=(c,τ,y)) (support hy)]

theorem Valid.splits (ξ ζ : E → Ch X) (hr : ∀ e, readsResidues p.k (ξ e*ζ e)) (η θ : ℝ) :
    Splits (p.machine S n p.J η θ) (p.dualRead S ξ ζ) (fun e => p.response (ξ e * ζ e)) := by
  intro e x f
  simp only [Fintype.sum_prod_type,paint,machine,dualRead,liftRaw]
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  let D := (uniform (bins b):ℂ) * f (rotating S τ)
  have hu := congrArg (D * ·) (h.transform S (ξ e) (ζ e) (hr e) x c τ)
  simp only [D,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,mul_sum] at hu ⊢
  refine Eq.trans ?_ (hu.trans ?_)
  · exact sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => by ring

end Recipe

end Clock

end Phase
end Ohmic
