module

public import Ohmic.Doublet

/-! An ordered neutral two-mark word and its multiplicity. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {n : ℕ}

/-- The second mark either follows the first in the other species, or undoes it. -/
def mate (m : Mark) (f : Bool) : Mark :=
  if f then (!m.1,m.2) else (m.1,!m.2)

theorem mate_neutral (m : Mark) (f : Bool) : diff m + diff (mate m f) = 0 := by
  rcases m with ⟨_|_,_|_⟩ <;> cases f <;> decide

theorem mate_all (m d : Mark) (h : diff m + diff d = 0) : ∃ f, mate m f = d := by
  rcases m with ⟨_|_,_|_⟩ <;> rcases d with ⟨_|_,_|_⟩ <;> revert h <;> decide

theorem mate_inj (m : Mark) : Function.Injective (mate m) := by
  intro f g
  rcases m with ⟨_|_,_|_⟩ <;> cases f <;> cases g <;> decide

theorem mate_hop (s : Bool) (m : Mark) (f : Bool) :
    hop s m + hop s (mate m f) = if f then orient m.2 else 0 := by
  rcases m with ⟨_|_,_|_⟩ <;> cases f <;> cases s <;> decide

abbrev Span (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def draw (p : Span n) (m : Mark) (f : Bool) (i : Fin n) : Slot :=
  if i = p.val.1 then some m else if i = p.val.2 then some (mate m f) else none

theorem draw_1 (p : Span n) (m : Mark) (f : Bool) : draw p m f p.val.1 = some m := by
  simp [draw]

theorem draw_2 (p : Span n) (m : Mark) (f : Bool) :
    draw p m f p.val.2 = some (mate m f) := by simp [draw,p.property.ne']

theorem draw_none (p : Span n) (m : Mark) (f : Bool) (i : Fin n) :
    draw p m f i = none ↔ i ≠ p.val.1 ∧ i ≠ p.val.2 := by
  by_cases h : i = p.val.1 <;> by_cases h' : i = p.val.2 <;> simp [draw,h,h',p.property.ne,p.property.ne']

theorem draw_ne (p : Span n) (m : Mark) (f : Bool) (i : Fin n) :
    draw p m f i ≠ none ↔ i = p.val.1 ∨ i = p.val.2 := by
  rw [Ne,draw_none]
  tauto

theorem draw_sum {G : Type} [AddCommMonoid G] (p : Span n) (m : Mark) (f : Bool)
    (d : Fin n → Slot → G) (hd : ∀ i, d i none = 0) :
    ∑ i, d i (draw p m f i) = d p.val.1 (some m) + d p.val.2 (some (mate m f)) := by
  rw [← add_sum_erase _ _ (mem_univ p.val.1),← add_sum_erase _ _
    (mem_erase.mpr ⟨p.property.ne',mem_univ p.val.2⟩),draw_1,draw_2,sum_eq_zero,add_zero]
  intro i hi
  rw [(draw_none ..).mpr ⟨(mem_erase.mp (mem_erase.mp hi).2).1,(mem_erase.mp hi).1⟩,hd]

theorem marks_draw (p : Span n) (m : Mark) (f : Bool) : marks (draw p m f) = 2 := by
  rw [marks,draw_sum p m f (fun _ => deg) (by simp [deg])]
  rfl

theorem draw_total (p : Span n) (m : Mark) (f : Bool) (d : Mark → ℤ) :
    total (markCharge d) (draw p m f) = d m + d (mate m f) := by
  rw [total,draw_sum p m f (fun _ => markCharge d) (by simp [markCharge])]
  rfl

theorem simple_draw (p : Span n) (m : Mark) (f : Bool) : simple (draw p m f) :=
  ⟨(marks_draw ..).le,(draw_total p m f diff).trans (mate_neutral ..)⟩

theorem draw_inj {p q : Span n} {m d : Mark} {f g : Bool} (h : draw p m f = draw q d g) :
    p = q ∧ m = d ∧ f = g := by
  have hp := p.property
  have hq := q.property
  have hh (i : Fin n) : i = p.val.1 ∨ i = p.val.2 ↔ i = q.val.1 ∨ i = q.val.2 := by
    rw [← draw_ne p m f,← draw_ne q d g,h]
  have h₁ := (hh p.val.1).mp (Or.inl rfl)
  have h₂ := (hh p.val.2).mp (Or.inr rfl)
  have he : p = q := Subtype.ext (Prod.ext (by omega) (by omega))
  subst q
  have ha := congrFun h p.val.1
  simp only [draw_1,Option.some.injEq] at ha
  subst d
  have hb := congrFun h p.val.2
  simp only [draw_2,Option.some.injEq] at hb
  exact ⟨rfl,rfl,mate_inj m hb⟩

end Clock

end Phase
end Ohmic
