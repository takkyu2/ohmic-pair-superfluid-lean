module

public import Ohmic.Scalars
public import Ohmic.Sandwich
public import Ohmic.Readout

/-! Physical, finite-volume current law. Auxiliary variables do not appear in this definition. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

structure Matter where
  b : ℕ
  blocks : 0 < b
  J : ℝ
  w : ℝ
  d : Well
  C : ℝ

namespace Matter

variable (m : Matter)

instance : NeZero m.b := ⟨m.blocks.ne'⟩

def hopping := m.J * strong m.b / m.d.ν

def alpha := m.C ^ 2 / (2*m.w)

structure Proper : Prop where
  well : m.d.Proper
  jump : 0 < m.J
  low : 0 < m.w
  high : m.w ≤ 1/2
  cp : 0 < m.C

theorem physical_parameters (h : m.Proper) :
    0 < m.hopping ∧ 0 < m.alpha ∧ 2*m.alpha*m.w = m.C^2 ∧ 0 < m.d.U := by
  have hb := m.blocks
  have hj := h.jump
  have hn := h.well.pos
  have hw := h.low
  have hC := h.cp
  refine ⟨?_,?_,?_,h.well.repels⟩
  · unfold hopping strong strength; positivity
  · unfold alpha; positivity
  unfold alpha
  field_simp

abbrev History (E : Type) (n : ℕ) := E → Tape m.b n

variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [AddCommGroup X] [Fintype X] {n : ℕ}
    (H : E → Finset V) (A : E → V → ℤ)

/-- The only edge factor is the ordinary hopping coefficient to the power of
the number of marks. The normalized creation and annihilation factors live on the sites. -/
def weight (x : m.History E n) :=
  stateWeight (bare m.b m.J) (m.d.physical H A m.w m.C) x

def twist (ξ ζ : E → Ch X) (e : E) (z : Tape m.b n) := spinPhase (ξ e) (ζ e) z

def angle (n : ℕ) (ξ ζ : E → Ch X) :=
  value (bare m.b m.J) (m.twist (n:=n) ξ ζ) (m.d.physical H A m.w m.C)

omit [DecidableEq E] in
theorem nonnegative (h : m.Proper) (x : m.History E n) : 0 ≤ m.weight H A x :=
  mul_nonneg (prod_nonneg fun _ _ => bare_nn _ h.jump.le _)
    (prod_nonneg fun _ _ => Well.physical_nn h.well _ _ _ _ _ _)

omit [Fintype X] in
theorem angle_sum (ξ ζ : E → Ch X) (x : X) :
    m.angle H A n ξ ζ x =
      ∑ y : m.History E n, m.weight H A y * cs (totalChar (m.twist ξ ζ) y) x := by
  simp [angle,value,pressure,weighted_terms,cs,Complex.re_sum,weight]

omit [Fintype X] in
theorem angle_hidden (p : Recipe) (S : Finset (Fin (bins m.b))) (ξ ζ : E → Ch X) (n : ℕ) :
    m.angle H A n ξ ζ = value (liftRaw m.b m.J) (p.dualRead (n:=n) S ξ ζ)
      (p.observe S m.d H A m.w m.C) := by
  funext x
  let f (y : m.History E n) := (∏ i, m.d.physical H A m.w m.C i y) *
    cs (totalChar (m.twist ξ ζ) y) x
  have he := product_push (E:=E) (p.raw_eq (n:=n) m.J S) f
  simp only [law,f,cs,totalChar,twist,Function.comp_apply] at he
  rw [angle_sum]
  have hv {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (φ : E → Ω → Ch X) (R : V → (E → Ω) → ℝ) :
      value q φ R x = ∑ y, stateWeight q R y * cs (totalChar φ y) x := by
    simp [value,pressure,weighted_terms,cs,Complex.re_sum]
  rw [hv]
  simpa only [weight,stateWeight,cs,mul_assoc,totalChar,twist,Recipe.dualRead,Recipe.observe]
    using he.symm

end Matter

end Clock

end Phase
end Ohmic
