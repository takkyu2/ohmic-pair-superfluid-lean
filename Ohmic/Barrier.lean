module

public import Ohmic.BadWalk

/-! Absence of long paths gives a cut separating the starting site from distant sites. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {V : Type} [DecidableEq V] {B : V → Finset V} {d : V → ℕ}
    {r : V → V → Prop} {U : Finset V} {x : V} {n : ℕ}

def barrier (r : V → V → Prop) (U : Finset V) (P : V → Prop) :=
  ∀ y z, P y → y ∉ U → z ∉ U → r y z → P z

theorem isolate (hb : ∀ v, v ∈ B v)
    (hr : ∀ y z, r y z → z ∈ B y ∧ d z ≤ d y + 1)
    (hw : ¬walk B (n+1) x U) :
    ∃ P : V → Prop, P x ∧ barrier r U P ∧ ∀ y, P y → d y ≤ d x + n := by
  induction n generalizing U x with
  | zero =>
    have hx : x ∈ U := by
      by_contra hn
      exact hw ⟨hn,x,hb x,trivial⟩
    exact ⟨fun y => y = x,rfl,fun y _ he h _ _ => (h (he.symm ▸ hx)).elim,
      fun y he => by dsimp at he; subst y; exact le_rfl⟩
  | succ n ih =>
    by_cases hx : x ∈ U
    · exact ⟨fun y => y = x,rfl,fun y _ he h _ _ => (h (he.symm ▸ hx)).elim,
        fun y he => by dsimp at he; subst y; omega⟩
    let P (y : V) := y = x ∨ ∃ v, r x v ∧ ∃ Q : V → Prop,
      Q y ∧ barrier r (insert x U) Q ∧ ∀ z, Q z → d z ≤ d v + n
    refine ⟨P,Or.inl rfl,?_,?_⟩
    · intro y z hy hy' hz' h
      by_cases hz : z = x
      · exact Or.inl hz
      by_cases he : y = x
      · subst y
        obtain ⟨Q',hq,hb'',hd'⟩ := ih (U:=insert x U) (x:=z)
          (fun hc => hw ⟨hx,z,(hr _ _ h).1,hc⟩)
        exact Or.inr ⟨z,h,Q',hq,hb'',hd'⟩
      obtain ⟨v,hv,Q,hQ,hb',hd⟩ := hy.resolve_left he
      exact Or.inr ⟨v,hv,Q,hb' _ _ hQ (by simp [he,hy']) (by simp [hz,hz']) h,hb',hd⟩
    intro y hy
    rcases hy with rfl|⟨v,hv,Q,hQ,_,hd⟩
    · omega
    have := hd _ hQ
    have := (hr _ _ hv).2
    omega

end Clock.Dyson

end Phase
end Ohmic
