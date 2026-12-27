module

public import Ohmic.LayerWalk
public import Ohmic.Distance

/-! A cubic torus with three periodic directions and its exact cut into planes. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Cube

abbrev Triple (A : Type) := A × A × A
abbrev Vertex (n : ℕ) := Triple (Coord n)
abbrev Axis := Option Bool
abbrev Edge (n : ℕ) := Vertex n × Axis

variable {n : ℕ} {X : Type} [AddCommGroup X] [Fintype X]
    (s : Scale) (χ : Ch X)

def unit : Axis → Vertex n
  | none => (1,0,0)
  | some false => (0,1,0)
  | some true => (0,0,1)

def steps (n : ℕ) (e : Edge n) := (e.1 - unit e.2,e.1)

def link (θ : Vertex n → X) (p : Vertex n) (d : Axis) := bond s.w χ (θ (p-unit d)-θ p)

def density (θ : Vertex n → X) := ∏ p, ∏ d, link s χ θ p d

theorem positive (θ : Vertex n → X) : 0 < density s χ θ :=
  prod_pos fun _ _ => prod_pos fun _ _ => s.positive χ _

def turn {A : Type} (b : Bool) : Triple A ≃ Triple A where
  toFun p := if b then (p.2.2,p.2.1,p.1) else (p.2.1,p.1,p.2.2)
  invFun p := if b then (p.2.2,p.2.1,p.1) else (p.2.1,p.1,p.2.2)
  left_inv p := by cases b <;> rfl
  right_inv p := by cases b <;> rfl

omit [Fintype X] in
theorem rotate (θ : Vertex n → X) (b : Bool) :
    density s χ θ = density s χ (θ ∘ turn b) := by
  symm
  refine Fintype.prod_equiv (turn b) _ _ fun p => ?_
  refine Fintype.prod_equiv (Equiv.swap none (some b)) _ _ fun d => ?_
  have he : turn b (p-unit d) = turn b p - unit (Equiv.swap none (some b) d) := by
    rcases d with _|(_|_) <;> cases b <;> simp [turn,unit,Equiv.swap_apply_def]
  simp only [link,Function.comp_apply,he]

def inPlane (σ : Site n → X) := ∏ i, ∏ b : Bool, bond s.w χ (σ (i-QXY.step b)-σ i)

def half (σ : Site n → X) := Real.sqrt (inPlane s χ σ)

omit [Fintype X] in
theorem half_nn (σ : Site n → X) : 0 ≤ half s χ σ := Real.sqrt_nonneg _

theorem half_sq (σ : Site n → X) : half s χ σ * half s χ σ = inPlane s χ σ :=
  Real.mul_self_sqrt (prod_nonneg fun _ _ => prod_nonneg fun _ _ => (s.positive χ _).le)

theorem to_chain (θ : Vertex n → X) :
    density s χ θ = RingChain.loop (Slice.step s χ (half s χ)) (Function.curry θ) := by
  let x := Function.curry θ
  have he : (∏ j, half s χ (x (j-1))) = ∏ j, half s χ (x j) :=
    (Equiv.subRight 1).prod_comp (fun j => half s χ (x j))
  rw [density,Fintype.prod_prod_type,RingChain.loop]
  change _ = ∏ j, half s χ (x (j-1)) * half s χ (x j) * Slice.links s χ (x (j-1)) (x j)
  rw [prod_mul_distrib,prod_mul_distrib,he,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [half_sq,inPlane,Slice.links,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_option,mul_comm]
  rcases i with ⟨k,l⟩
  simp [link,unit,QXY.step,x]

end Cube

end Phase
end Ohmic
