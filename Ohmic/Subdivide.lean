module

public import Ohmic.Boxes

/-! Exact subdivision of a periodic cube into eight translates. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Cube

variable {n m : ℕ} {X : Type} [AddCommGroup X] (χ : Ch X) (a : ℂ)

def halves (m : ℕ) : (Fin m × Bool) ≃ (Fin m ⊕ Fin m) where
  toFun p := if p.2 then .inr p.1 else .inl p.1
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by rintro ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

def merge (m : ℕ) := (halves m).trans finSumFinEquiv

def eight (m : ℕ) : Triple (Fin m) × Triple Bool ≃ Triple (Fin (m+m)) where
  toFun p := (merge m (p.1.1,p.2.1),merge m (p.1.2.1,p.2.2.1),
    merge m (p.1.2.2,p.2.2.2))
  invFun p := (((merge m).symm p.1 |>.1, (merge m).symm p.2.1 |>.1, (merge m).symm p.2.2 |>.1),
    ((merge m).symm p.1 |>.2, (merge m).symm p.2.1 |>.2, (merge m).symm p.2.2 |>.2))
  left_inv p := by simp
  right_inv p := by simp

def jump (m : ℕ) (b : Bool) := if b then m else 0

def move (p : Vertex n) (u v w : ℕ) : Vertex n :=
  (p.1 + (u:Coord n),p.2.1 + (v:Coord n),p.2.2 + (w:Coord n))

def corner (p : Vertex n) (m : ℕ) (b : Triple Bool) :=
  move p (jump m b.1) (jump m b.2.1) (jump m b.2.2)

theorem split_merge (i : Fin m) (b : Bool) : (merge m (i,b)).val = jump m b + i.val := by
  cases b <;> simp [merge,halves,jump,add_comm]

theorem mean_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean f = mean (fun i => f (e i)) := by
  rw [mean,mean,Fintype.card_congr e,e.sum_comp f]

theorem divide (p : Vertex n) (θ : Vertex n → X) :
    box χ a (m+m) p θ = mean (fun b => box χ a m (corner p m b) θ) := by
  rw [box,mean_equiv (eight m),mean_prod]
  simp only [box,eight,Equiv.coe_fn_mk,spot,scatter,split_merge,Nat.cast_add,corner,move,add_assoc]

end Cube

end Phase
end Ohmic
