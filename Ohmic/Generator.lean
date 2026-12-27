module

public import Ohmic.ProtectMass

/-! The complex generating function for axial currents uses only the physical clock histories. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {E V X Ω : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X] [Fintype Ω] {b n : ℕ}

theorem complex_push {Λ : Type} [Fintype Λ] {p : Ω → ℝ} {q : Λ → ℝ} {π : Ω → Λ}
    (h : ∀ z, ∑ y, p y * bit (π y = z) = q z) (f : (E → Λ) → ℂ) :
    ∑ x : E → Ω, (law p x:ℂ) * f (π ∘ x) = ∑ z, (law q z:ℂ) * f z := by
  apply Complex.ext
  · simpa [Complex.re_sum] using product_push h (fun y => (f y).re)
  simpa [Complex.im_sum] using product_push h (fun y => (f y).im)

def pairing (f : E → ℂ) (z : E → ℤ) := ∑ i, f i * (z i:ℂ)

omit [DecidableEq V] [Fintype X] in
theorem full_terms (p : Ω → ℝ) (φ : E → Ω → Ch X) (Q : V → (E → Ω) → ℝ)
    (x : X) (u : E → ℂ) (f : Ω → ℤ) :
    full (bias (paint p φ x) u f) Q =
      ∑ y, (stateWeight p Q y:ℂ) * totalChar φ y x * Complex.exp (pairing u (f ∘ y)) := by
  simp only [full,moment,eval,Tensor.weight,paint,bias,prod_mul_distrib,liftSite,pairing,
    stateWeight,totalChar,_root_.prod_apply,Complex.ofReal_mul,Complex.ofReal_prod,Complex.exp_sum,
    Function.comp_apply]
  exact sum_congr rfl fun _ _ => by ring

variable (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (n : ℕ)
    (ξ ζ : E → Ch X) (x : X) (s : Bool)

def generator (u : E → ℂ) :=
  ∑ y : m.History E n, (m.weight H A y:ℂ) * phase ξ ζ (flows y) x *
    Complex.exp (pairing u (axial s (flows y)))

omit [Fintype X] in
theorem generator_hidden (P : Recipe) (S : Finset (Fin (bins m.b))) (u : E → ℂ) :
    generator H A m n ξ ζ x s u = full
      (bias (paint (liftRaw (n:=n) m.b m.J) (P.dualRead S ξ ζ) x) u (charges P S s))
      (P.observe S m.d H A m.w m.C) := by
  let F (y : m.History E n) :=
    (factors H A m y:ℂ) * phase ξ ζ (flows y) x *
      Complex.exp (pairing u (axial s (flows y)))
  have he := complex_push (P.raw_eq (n:=n) m.J S) F
  rw [generator,full_terms]
  simp only [Matter.weight,stateWeight,Complex.ofReal_mul,Complex.ofReal_prod,mul_assoc]
  simp only [F,factors,law,Complex.ofReal_prod,mul_assoc] at he
  exact he.symm

omit [Fintype X] in
theorem generator_zero :
    (generator H A m n ξ ζ x s 0).re = m.angle H A n ξ ζ x := by
  simp [generator,angle_eq,finiteSum,pairing,Complex.re_sum,cs]

omit [Fintype E] [DecidableEq E] in
theorem axial_neg (z : Current E) : axial s (-z) = -axial s z := by
  ext
  simp [axial,channel]
  ring

theorem conjugate_generator (u : E → ℝ) :
    generator H A m n ξ ζ x s (fun e => -(u e:ℂ)) =
      star (generator H A m n ξ ζ x s (fun e => (u e:ℂ))) := by
  rw [generator,← Equiv.sum_comp (play m E n),generator,star_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [play_weight,play_flows,phase_neg,AddChar.inv_apply,AddChar.map_neg_eq_conj,axial_neg]
  simp [pairing,← Complex.exp_conj]

end Clock.Dyson

end Phase
end Ohmic
