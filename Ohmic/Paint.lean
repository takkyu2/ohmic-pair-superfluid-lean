module

public import Ohmic.Pressure

/-! A shadow-independent Fourier law, the corresponding twists and their positive expansions. -/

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

variable {E V Ω X : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [AddCommGroup X] [Fintype X] {b n : ℕ}
    {d : Device Ω b n} {R : V → (E → Ω) → ℝ} {φ : E → Ω → Ch X}
    {rev : Ω ≃ Ω} {k : E → X → ℝ} {c : ℝ}

def paint (p : Ω → ℝ) (φ : E → Ω → Ch X) (x : X) (e : E) (z : Ω) : ℂ :=
  p z * φ e z x

def value (p : Ω → ℝ) (φ : E → Ω → Ch X) (R : V → (E → Ω) → ℝ) (x : X) :=
  pressure (paint p φ x) R

def stateWeight (p : Ω → ℝ) (R : V → (E → Ω) → ℝ) (y : E → Ω) :=
  (∏ i, p (y i)) * ∏ v, R v y

def totalChar (φ : E → Ω → Ch X) (y : E → Ω) := ∏ e, φ e (y e)

omit [Fintype X] [DecidableEq V] in
theorem weighted_terms (p : Ω → ℝ) (φ : E → Ω → Ch X) (R : V → (E → Ω) → ℝ) (x : X) :
    moment (paint p φ x) (liftSite R) univ =
      ∑ y, (stateWeight p R y:ℂ) * totalChar φ y x := by
  simp only [moment,eval,Tensor.weight,paint,prod_mul_distrib,liftSite,
    stateWeight,totalChar,_root_.prod_apply,Complex.ofReal_mul,Complex.ofReal_prod]
  exact sum_congr rfl fun _ _ => mul_right_comm ..

omit [DecidableEq V] [Fintype X] in
theorem value_safe {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z) (φ : E → Ω → Ch X)
    (hr : ∀ i y, 0 ≤ R i y) : Safe (value p φ R) := by
  have he : value p φ R = fun x => ∑ y, stateWeight p R y * cs (totalChar φ y) x := by
    funext x
    simp [value,pressure,weighted_terms,cs,Complex.re_sum]
  rw [he]
  exact Safe.fsum _ fun y _ => (safe_cos _).scale (mul_nonneg
    (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hr _ _))

/-- Conditional on an arbitrary shadow test, the good edge has the same Fourier transform. -/
def Splits (d : Device Ω b n) (φ : E → Ω → Ch X) (k : E → X → ℝ) :=
  ∀ e x (f : Finset (Fin (bins b)) → ℂ),
    ∑ z, paint d.p φ x e z * ((d.g z : ℂ)^2 * f (d.binsAt z)) =
      (k e x : ℂ) * ∑ z, (d.p z:ℂ) * ((d.g z:ℂ)^2 * f (d.binsAt z))

structure Reflection (d : Device Ω b n) (rev : Ω ≃ Ω) (φ : E → Ω → Ch X) : Prop where
  same : ∀ z, d.p (rev z) = d.p z
  even : ∀ z, d.g (rev z) = d.g z
  shadow : ∀ z y, Disjoint (d.binsAt (rev z)) (d.binsAt (rev y)) ↔ Disjoint (d.binsAt z) (d.binsAt y)
  twist : ∀ e z x, φ e (rev z) x = star (φ e z x)

omit [Fintype E] [DecidableEq E] [Fintype X] [Fintype Ω] in
theorem Reflection.star (hr : Reflection d rev φ) (x : X) (e : E) (z : Ω) :
    paint d.p φ x e (rev z) = star (paint d.p φ x e z) := by
  simp [paint,hr.same,hr.twist]

omit [Fintype E] [DecidableEq E] in
theorem Splits.tilt (h : Splits d φ k) (hr : Reflection d rev φ)
    (hp : ∀ z, 0 ≤ d.p z) (hc : 1 ≤ c)
    (hm : ∀ e x, 1 ≤ c * (k e x * normalizer d.p d.g)) (x : X) :
    Tilt d (paint d.p φ x) (fun e => k e x * normalizer d.p d.g) rev c := by
  refine ⟨?_,?_,?_,hr.star x,hr.even,hc⟩
  · intro e
    simpa [normalizer] using h e x (fun _ => 1)
  · intro e
    exact pos_of_mul_pos_right (zero_lt_one.trans_le (hm e x)) (zero_le_one.trans hc)
  intro e z
  rw [paint,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp _),AddChar.norm_apply,mul_one,
    mul_comm c (d.p z),mul_assoc]
  exact le_mul_of_one_le_right (hp _) (hm e x)

omit [DecidableEq E] [Fintype X] [Fintype Ω] [Fintype V] in
theorem Reflection.lower (hr : Reflection d rev φ) (H : E → Finset V) (i : V) (x : E → Ω) :
    d.lower H i (rev ∘ x) = d.lower H i x := by
  simp [Device.lower,gate,Clock.center,hr.even,clear,Set.Pairwise,hr.shadow]

omit [DecidableEq V] [Fintype X] in
theorem Reflection.expand (hr : Reflection d rev φ) (hq : ∀ i y, R i (rev ∘ y) = R i y) :
    Expansion (value d.p φ R) (stateWeight d.p R) (totalChar φ) := by
  intro x
  have hh := polarity rev (hr.star x) (F:=liftSite R)
    (fun i y => by simp [liftSite,hq]) univ
  have he : (value d.p φ R x : ℂ) = moment (paint d.p φ x) (liftSite R) univ :=
    Complex.ext rfl (by rw [Complex.ofReal_im,hh])
  rw [he,weighted_terms]
  exact hasSum_fintype _

end Clock

end Phase
end Ohmic
