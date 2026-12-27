module

public import Ohmic.Occupation

/-! An integer involution between initial occupations and minima of the hole history. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

variable {k : ℕ} {d : Well} {u : Fin k → ℝ} {Z : Counts k} {m : Minima}

def fromStart (Z : Counts k) (m : Minima) : Counts k :=
  fun s S => (baseHole m s : ℤ) + Z s S

def turn (d : Well) (u : Fin k → ℝ) (Z : Counts k) (m : Minima) : Minima :=
  (d.ν - (m.1 + (highest u Z true).toNat),d.ν - (m.2 + (highest u Z false).toNat))

theorem empty_prefix (u : Fin k → ℝ) : ∃ j, before u j = ∅ := by
  by_cases h : (univ : Finset (Fin k)).Nonempty
  · obtain ⟨i,_,hi⟩ := exists_min_image _ u h
    refine ⟨some i,?_⟩
    change (univ.filter fun j => u j < u i) = ∅
    exact filter_eq_empty_iff.mpr fun j hj => not_lt.mpr (hi j hj)
  exact ⟨none,not_nonempty_iff_eq_empty.mp h⟩

theorem nonneg (hz : ∀ s, Z s ∅ = 0) (u : Fin k → ℝ) (s : Bool) :
    0 ≤ highest u Z s := by
  obtain ⟨j,hj⟩ := empty_prefix u
  simpa only [highest,hj,hz] using le_sup' (fun i => Z s (before u i)) (mem_univ j)

def fits (d : Well) (u : Fin k → ℝ) (Z : Counts k) (m : Minima) :=
  ∀ s, (baseHole m s : ℤ) + highest u Z s ≤ d.ν

theorem fits_fromStart (h : legal d u (fromStart Z m)) : fits d u Z m := by
  intro s
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => Z s (before u j))
  rw [highest,hi]
  exact (h s i).2

theorem fits_occupation (hz : ∀ s, Z s ∅ = 0) (h : legal d u (occupation d u Z m)) :
    fits d u Z m := by
  obtain ⟨j,hj⟩ := empty_prefix u
  intro s
  have he := (h s j).1
  rw [occupation,hj,hz] at he
  omega

theorem turn_level (hz : ∀ s, Z s ∅ = 0) (hf : fits d u Z m) (s : Bool) :
    (baseHole (turn d u Z m) s:ℤ) = d.ν - ((baseHole m s:ℤ) + highest u Z s) := by
  have hp := nonneg hz u s
  specialize hf s
  cases s <;> simp [turn,baseHole] at * <;> omega

theorem turn_mem (d : Well) (u : Fin k → ℝ) (Z : Counts k) (m : Minima) :
    turn d u Z m ∈ Well.space (d.ν+1) := by
  simp only [turn,Well.space,mem_product,mem_range]
  omega

theorem turn_twice (hz : ∀ s, Z s ∅ = 0) (hf : fits d u Z m) :
    turn d u Z (turn d u Z m) = m := by
  have hp := nonneg hz u true
  have hq := nonneg hz u false
  have ht := hf true
  have hs := hf false
  simp [baseHole] at ht hs
  apply Prod.ext <;> simp only [turn] <;> omega

theorem to_hole (hz : ∀ s, Z s ∅ = 0) (hf : fits d u Z m) :
    occupation d u Z (turn d u Z m) = fromStart Z m := by
  funext s S
  rw [occupation,turn_level hz hf,fromStart]
  ring

theorem to_start (hz : ∀ s, Z s ∅ = 0) (hf : fits d u Z m) :
    fromStart Z (turn d u Z m) = occupation d u Z m := by
  funext s S
  rw [fromStart,turn_level hz hf,occupation]
  ring

theorem reindex (d : Well) (u : Fin k → ℝ) (hz : ∀ s, Z s ∅ = 0)
    (F : Counts k → ℝ) :
    ∑ m ∈ Well.space (d.ν+1), (if legal d u (fromStart Z m) then F (fromStart Z m) else 0) =
      ∑ m ∈ Well.space (d.ν+1), if legal d u (occupation d u Z m) then
        F (occupation d u Z m) else 0 := by
  rw [← sum_filter,← sum_filter]
  apply sum_nbij' (turn d u Z) (turn d u Z)
  · intro m hm
    have h := (mem_filter.mp hm).2
    exact mem_filter.mpr ⟨turn_mem ..,by rwa [to_hole hz (fits_fromStart h)]⟩
  · intro m hm
    have h := (mem_filter.mp hm).2
    exact mem_filter.mpr ⟨turn_mem ..,by rwa [to_start hz (fits_occupation hz h)]⟩
  · exact fun _ hm => turn_twice hz (fits_fromStart (mem_filter.mp hm).2)
  · exact fun _ hm => turn_twice hz (fits_occupation hz (mem_filter.mp hm).2)
  · intro m hm
    rw [to_hole hz (fits_fromStart (mem_filter.mp hm).2)]

end Micro

end Clock.Dyson

end Phase
end Ohmic
