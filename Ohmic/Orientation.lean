module

public import Ohmic.LiftCut
public import Ohmic.CubicOrder

/-! Oriented lattice edges of a periodic box. Each edge changes one coordinate by one. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {V E I : Type} {n : ℕ}

def corners [DecidableEq V] (b : E → V × V) (e : E) : Finset V := {(b e).1,(b e).2}

theorem mem_corners [DecidableEq V] {b : E → V × V} {e : E} {x : V} :
    x ∈ corners b e ↔ x = (b e).1 ∨ x = (b e).2 := by simp [corners]

structure Axes (n : ℕ) (b : E → V × V) (dir : E → I) (π : I → V → Coord n)
    [DecidableEq I] : Prop where
  left : Function.Injective (fun e => ((b e).1,dir e))
  right : Function.Injective (fun e => ((b e).2,dir e))
  rise : ∀ i e, π i (b e).2 - π i (b e).1 = if i = dir e then 1 else 0

variable [DecidableEq I] {b : E → V × V} {dir : E → I} {π : I → V → Coord n}

theorem small_nz (n m : ℕ) (hm : 0 < m) (hu : m ≤ 3) : (m : Coord n) ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold QXY.side; omega),ZMod.val_zero] at he
  omega

theorem step_nz (n : ℕ) : (1 : Coord n) ≠ 0 := by simpa using small_nz n 1 (by decide) (by decide)
theorem pair_nz (n : ℕ) : (2 : Coord n) ≠ 0 := by simpa using small_nz n 2 (by decide) (by decide)
theorem triple_nz (n : ℕ) : (3 : Coord n) ≠ 0 := by simpa using small_nz n 3 (by decide) (by decide)

namespace Axes

variable (h : Axes n b dir π)
include h

theorem proper (e : E) : (b e).1 ≠ (b e).2 := by
  intro he
  have hh := h.rise (dir e) e
  rw [he,sub_self,ite_eq_left rfl] at hh
  exact step_nz n hh.symm

theorem inj : Function.Injective b := by
  intro e f he
  have hd : dir e = dir f := by
    by_contra hn
    have hh := h.rise (dir e) e
    rw [he,h.rise,ite_eq_right hn,ite_eq_left rfl] at hh
    exact step_nz n hh.symm
  have hx : (b e).1 = (b f).1 := congrArg Prod.fst he
  exact h.left (Prod.ext hx hd)

variable [Fintype I]

def shade (π : I → V → Coord n) (v : V) : Coord n := ∑ i, π i v

theorem color (e : E) : shade π (b e).2 - shade π (b e).1 = 1 := by
  simp [shade,← sum_sub_distrib,h.rise]

variable [DecidableEq V]

theorem simple : Function.Injective (corners b) := by
  intro e f he
  have h₁ := (mem_corners (b:=b) (e:=e) (x:=(b e).1)).mpr (Or.inl rfl)
  have h₂ := (mem_corners (b:=b) (e:=e) (x:=(b e).2)).mpr (Or.inr rfl)
  rw [he,mem_corners] at h₁ h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact (h.proper e (h₁.trans h₂.symm)).elim
  · exact h.inj (Prod.ext h₁ h₂)
  · have he' := h.color e
    rw [h₁,h₂,← neg_sub,h.color] at he'
    apply False.elim
    apply pair_nz n
    linear_combination -he'
  exact (h.proper e (h₁.trans h₂.symm)).elim

omit [Fintype I] in
theorem link : Linked (corners b) (flowCharge b) := by
  intro e v
  by_cases h₁ : v = (b e).1
  · simp [flowCharge,dip,h₁,h.proper e,corners]
  simp [flowCharge,dip,h₁,corners]

omit [Fintype I] in
theorem unit : UnitEnds (corners b) (flowCharge b) := by
  intro e v hv
  rcases mem_corners.mp hv with rfl|rfl <;>
    simp [flowCharge,dip,h.proper e,(h.proper e).symm]

end Axes

end Clock.Dyson

end Phase
end Ohmic
