module

public import Ohmic.HardDuplicate

/-! Push a fixed charge-sector amplitude onto each of the two all-pair trials. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ} {x y z : Basis V (equal k)} {f : Basis V (equal k) → ℝ} {r : V → ℝ}

structure Recolor (r : V → ℝ) (y : Basis V (equal k)) (f : Basis V (equal k) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  block : ∀ x, f x ≠ 0 → spin x = r
  shape : ∀ i, spin y i ^ 2 = r i ^ 2

def push (y : Basis V (equal k)) (s : Bool) (f : Basis V (equal k) → ℝ)
    (z : Basis V (equal k)) := ∑ x, if duplicate y s x = z then f x else 0

theorem pushed (y : Basis V (equal k)) (s : Bool) (f g : Basis V (equal k) → ℝ) :
    ∑ z, push y s f z * g z = ∑ x, f x * g (duplicate y s x) := by
  simp only [push,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem push_nonzero {s : Bool} (h : push y s f z ≠ 0) :
    ∃ x, f x ≠ 0 ∧ duplicate y s x = z := by
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases h : duplicate y s x = z
  · exact ⟨x,by simpa [h] using hx,h⟩
  simp [h] at hx

namespace Recolor
variable (h : Recolor r y f)
include h

theorem same (hx : f x ≠ 0) : Same x y := by
  intro i
  rw [h.block x hx,h.shape]

theorem on_image (s : Bool) (hx : f x ≠ 0) :
    push y s f (duplicate y s x) = f x := by
  unfold push
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    by_cases hh : f z = 0
    · simp [hh]
    have ht : duplicate y s z ≠ duplicate y s x := fun he =>
      hz (duplicate_inj (h.same hh) (h.same hx) ((h.block z hh).trans (h.block x hx).symm) he)
    simp [ht]
  simp

theorem pure (s : Bool) : Pure (push y s f) := by
  constructor
  · intro z
    refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact h.nn x
    exact le_rfl
  intro z hz
  obtain ⟨x,hx,rfl⟩ := push_nonzero hz
  exact duplicate_paired (h.same hx) s

theorem pinned (s : Bool) (i : V) (hi : i ∈ singles y) : Fixed (push y s f) i := by
  intro x z hx hz
  obtain ⟨a,ha,rfl⟩ := push_nonzero hx
  obtain ⟨b,hb,rfl⟩ := push_nonzero hz
  change spin y i ≠ 0 at hi
  simp [duplicate_val (h.same ha),duplicate_val (h.same hb),paint,hi]

theorem push_square (s : Bool) (g : Basis V (equal k) → ℝ) :
    (∑ z, g z * push y s f z ^ 2) =
      ∑ x, g (duplicate y s x) * f x ^ 2 := by
  have he (z) : g z * push y s f z ^ 2 = push y s f z * (g z * push y s f z) := by ring
  rw [Finset.sum_congr rfl (fun z _ => he z)]
  rw [pushed y s f (fun z => g z * push y s f z)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  rw [h.on_image s hx]
  ring

theorem norm (s : Bool) : scalarNorm (push y s f) = scalarNorm f := by
  simpa only [one_mul,scalarNorm] using h.push_square s (fun _ => 1)

theorem diag_push (s : Bool) (i j : V) : diag (push y s f) i j =
    ∑ x, different (duplicate y s x) i j * f x ^ 2 :=
  h.push_square s (fun z => different z i j)

end Recolor

end Ohmic.Fock.Hard
