module

public import Ohmic.Escape

/-! Periodic taxicab displacement and the longitudinal height of an edge after cutting a box. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [DecidableEq I] [Fintype I] {b : E → V × V} {dir : E → I} {n : ℕ}
    {π : I → V → Coord n}

def distance (π : I → V → Coord n) (x y : V) :=
  ∑ i, rad (π i y - π i x)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem distance_self (π : I → V → Coord n) (x : V) : distance π x x = 0 := by
  simp [distance,rad]

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem Axes.hop (h : Axes n b dir π) (x : V) : changes b 0 (distance π x) := by
  intro e _
  let f (i : I) (v : V) := rad (π i v - π i x)
  let D (i : I) := if i = dir e then 1 else 0
  have hh (i : I) :
      f i (b e).2 ≤ f i (b e).1 + D i ∧ f i (b e).1 ≤ f i (b e).2 + D i := by
    have he := h.rise i e
    by_cases hi : i = dir e
    · rw [ite_eq_left hi,sub_eq_iff_eq_add] at he
      simp only [f,D,ite_eq_left hi,he,add_sub_assoc]
      rw [add_comm (1 : Coord n)]
      exact rad_step (π i (b e).1 - π i x)
    rw [ite_eq_right hi,sub_eq_zero] at he
    simp [f,he,D,hi]
  constructor
  · simpa [D,f,distance,sum_add_distrib] using sum_le_sum (s:=univ) fun i _ => (hh i).1
  simpa [D,f,distance,sum_add_distrib] using sum_le_sum (s:=univ) fun i _ => (hh i).2

def seamAt (b : E → V × V) (dir : E → I) (π : I → V → Coord n) (i : I) (e : E) : ℤ :=
  if dir e = i ∧ π i (b e).1 = QXY.Ray.column n then 1 else 0

theorem last_coord (z : Coord n) :
    z = QXY.Ray.column n ↔ z.val + 1 = QXY.side n := by
  have hp : 0 < QXY.side n := by unfold QXY.side; omega
  rw [← (ZMod.val_injective _).eq_iff,QXY.Ray.column,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  omega

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype I] in
theorem Axes.no_cross (h : Axes n b dir π) (i : I) :
    changes b (seamAt b dir π i) (fun v => (π i v).val) := by
  intro e he
  dsimp only
  have hh := h.rise i e
  by_cases hi : i = dir e
  · have hz : (π i (b e).1).val + 1 ≠ QXY.side n :=
      fun hz => by simp [seamAt,show dir e = i ∧ π i (b e).1 = QXY.Ray.column n from ⟨hi.symm,(last_coord _).mpr hz⟩] at he
    rw [ite_eq_left hi,sub_eq_iff_eq_add,add_comm] at hh
    rw [hh,plus_one_val,ite_eq_right hz]
    omega
  rw [ite_eq_right hi,sub_eq_zero] at hh
  simp [hh]

omit [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype I] in
theorem Axes.cross (h : Axes n b dir π) (i : I) :
    crossCut b (seamAt b dir π i) (fun v => (π i v).val) (n+3) := by
  intro e he
  dsimp only
  have hp : dir e = i ∧ π i (b e).1 = QXY.Ray.column n := by
    by_contra hn
    simp [seamAt,hn] at he
  have hh := h.rise i e
  rw [ite_eq_left hp.1.symm,sub_eq_iff_eq_add,add_comm] at hh
  have hv := (last_coord _).mp hp.2
  refine ⟨ite_eq_left hp,by unfold QXY.side at hv; omega,?_⟩
  rw [hh,plus_one_val,ite_eq_left hv]

end Clock.Dyson

end Phase
end Ohmic
