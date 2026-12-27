module

public import Ohmic.SliceTrace

/-! An explicit filling criterion covers the vacuum and fully occupied sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

theorem fill_on {V : Type} {N M : ℕ} (s : Finset V) (h : N ≤ M * s.card) :
    ∃ m : State V M, ∑ j ∈ s, (m j).val = N := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp at h
    exact ⟨fun _ => 0,by simp [h]⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.mul_succ] at h
    obtain ⟨m,hm⟩ := ih (N:=N-M) (by omega)
    let f : State V M := fun j =>
      if j = i then ⟨min N M,Nat.lt_succ_of_le (min_le_right ..)⟩ else m j
    refine ⟨f,?_⟩
    have he : ∑ j ∈ s, (f j).val = N-M := by
      rw [← hm]
      exact sum_congr rfl fun j hj => by
        have hn : j ≠ i := by rintro rfl; exact hi hj
        simp [f,hn]
    rw [sum_insert hi,he]
    simp only [f,ite_eq_left rfl]
    omega

theorem fill {V : Type} [Fintype V] {N M : ℕ} (h : N ≤ M * Fintype.card V) :
    ∃ m : State V M, sector m = N := fill_on univ (by simpa using h)

end Ohmic.Slice
