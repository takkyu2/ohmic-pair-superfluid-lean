module

public import Ohmic.Stroke

/-! Exact enumeration of all regular one-edge blocks. -/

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

def idle (n : ℕ) : Word Slot n := fun _ => none

theorem empty_simple (n : ℕ) : simple (idle n) := by
  simp [simple,marks,deg,idle,neutral,total,markCharge]

theorem draw_all {x : Word Slot n} (h : simple x) (hx : x ≠ idle n) :
    ∃ p m f, draw p m f = x := by
  let s := univ.filter (fun i => x i ≠ none)
  have h₀ : marks x ≠ 0 := fun he => hx (funext (marks_nil.mp he))
  have hs : s.card = 2 := by
    have he : marks x = s.card := by
      have e (i : Fin n) : deg (x i) = if x i ≠ none then 1 else 0 := by simp [deg,ite_not]
      simp only [marks,e,← sum_filter,sum_const,smul_eq_mul,mul_one,s]
    rw [← he,h.two (Nat.pos_of_ne_zero h₀)]
  obtain ⟨i,j,hij,hij'⟩ := card_eq_two.mp hs
  have ho : ∃ i j : Fin n, i < j ∧ s = {i,j} := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨_,_,h,hij'⟩
    exact ⟨_,_,h,by rw [hij',pair_comm]⟩
  obtain ⟨i,j,hij,hij'⟩ := ho
  have hi : x i ≠ none := (mem_filter.mp (show i ∈ s by simp [hij'])).2
  have hj : x j ≠ none := (mem_filter.mp (show j ∈ s by simp [hij'])).2
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hj
  have hzero (k) (hi : k ≠ i) (hj : k ≠ j) : x k = none := by
    by_contra hne
    have : k ∈ s := mem_filter.mpr ⟨mem_univ _,hne⟩
    simp [hij',hi,hj] at this
  have hh : diff m + diff d = 0 := by
    have hc := h.2
    rw [neutral,total,← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.ne',mem_univ j⟩),sum_eq_zero,hm,hd,add_zero] at hc
    · exact hc
    intro k hk
    simp [hzero k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1,markCharge]
  obtain ⟨f,rfl⟩ := mate_all m d hh
  refine ⟨⟨(i,j),hij⟩,m,f,?_⟩
  funext k
  by_cases hi : k = i
  · simp [draw,hi,hm]
  by_cases hj : k = j
  · simp [draw,hj,hd,hij.ne']
  simp [draw,hi,hj,hzero k hi hj]

abbrev Script (n : ℕ) := Option (Span n × Mark × Bool)

def code : Script n → Word Slot n
  | none => idle n
  | some (p,m,f) => draw p m f

theorem draw_not_idle (p : Span n) (m : Mark) (f : Bool) : draw p m f ≠ idle n := by
  intro he
  have := marks_draw p m f
  simp [he,marks,idle,deg] at this

theorem code_inj : Function.Injective (code (n:=n)) := by
  rintro (_ | ⟨p,m,f⟩) (_ | ⟨q,d,g⟩) h
  · rfl
  · exact (draw_not_idle q d g h.symm).elim
  · exact (draw_not_idle p m f h).elim
  obtain ⟨rfl,rfl,rfl⟩ := draw_inj (p:=p) (q:=q) (m:=m) (d:=d) (f:=f) (g:=g) h
  rfl

theorem code_simple (a : Script n) : simple (code a) := by
  rcases a with _|⟨p,m,f⟩
  · exact empty_simple n
  exact simple_draw p m f

theorem decode {x : Word Slot n} (h : simple x) : ∃ a, code a = x := by
  by_cases hi : x = idle n
  · exact ⟨none,hi.symm⟩
  obtain ⟨p,m,f,he⟩ := draw_all h hi
  exact ⟨some (p,m,f),he⟩

theorem simple_sum {G : Type} [AddCommMonoid G] (F : Word Slot n → G) :
    ∑ x, (if simple x then F x else 0) = F (idle n) +
      ∑ p : Span n, ∑ m : Mark, ∑ f : Bool, F (draw p m f) := by
  have he : ∑ x, (if simple x then F x else 0) = ∑ a, F (code a) := by
    rw [← sum_filter]
    symm
    exact sum_bij' (fun a _ => code a) (fun x hx => (decode (mem_filter.mp hx).2).choose)
      (fun a _ => mem_filter.mpr ⟨mem_univ _,code_simple a⟩) (fun _ _ => mem_univ _)
      (fun a _ => code_inj ((decode (code_simple a)).choose_spec))
      (fun x hx => (decode (mem_filter.mp hx).2).choose_spec) (fun _ _ => rfl)
  rw [he,Fintype.sum_option]
  simp only [Fintype.sum_prod_type,code]

end Clock

end Phase
end Ohmic
