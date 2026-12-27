module

public import Ohmic.MirrorTime

/-! Permutation of neutral time bins. Only low-current histories are shuffled. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n : ℕ}

abbrev Order (B : ℕ) := Equiv.Perm (Fin B)

theorem can_route (s t : Finset (Fin B)) (h : s.card ≤ t.card) :
    ∃ e : Order B, ∀ i ∈ s, e i ∈ t := by
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq h
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq s u hc.symm
  refine ⟨e,fun i hi => hu ?_⟩
  rw [←he]
  exact mem_map.mpr ⟨i,hi,rfl⟩

def route (s t : Finset (Fin B)) : Order B :=
  if h : s.card ≤ t.card then (can_route s t h).choose else 1

theorem route_mem {s t : Finset (Fin B)} (h : s.card ≤ t.card) (i) (hi : i ∈ s) :
    route s t i ∈ t := by
  rw [route,dite_eq_left h]
  exact (can_route s t h).choose_spec i hi

def shuffle (τ : Order B) (y : Stream B n) : Stream B n := y ∘ τ.symm

theorem shuffle_left (τ : Order B) (y : Stream B n) :
    shuffle τ.symm (shuffle τ y) = y := by funext i; simp [shuffle]

theorem visits_shuffle (τ : Order B) (y : Stream B n) :
    visits (shuffle τ y) = visits y :=
  Equiv.sum_comp τ.symm (fun b => marks (y b))

theorem flux_shuffle (τ : Order B) (y : Stream B n) (s : Bool) :
    flux s (shuffle τ y) = flux s y :=
  Equiv.sum_comp τ.symm (fun b => total (markCharge (hop s)) (y b))

theorem paired_shuffle (τ : Order B) (y : Stream B n) :
    paired (shuffle τ y) ↔ paired y := by
  constructor
  · intro h b
    simpa [shuffle] using h (τ b)
  exact fun h b => h _

theorem energy_shuffle (τ : Order B) {y : Stream B n} (h : paired y) :
    energy (shuffle τ y) = energy y := by
  rw [energy_paired ((paired_shuffle ..).mpr h),energy_paired h,
    ← Equiv.sum_comp τ.symm (fun b => duration (y b))]
  rfl

namespace Recipe

variable (p : Recipe)

theorem cheap_shuffle (τ : Order B) (y : Stream B n) :
    p.cheap (shuffle τ y) ↔ p.cheap y := by
  simp only [cheap,lowWord,paired_shuffle,visits_shuffle,flux_shuffle]

def roll (τ : Order B) (y : Stream B n) := if p.cheap y then shuffle τ y else y

theorem roll_left (τ : Order B) (y : Stream B n) : p.roll τ.symm (p.roll τ y) = y := by
  by_cases h : p.cheap y <;> simp [roll,p.cheap_shuffle,h,shuffle_left]

def rollEquiv (n : ℕ) (τ : Order B) : Equiv.Perm (Stream B n) :=
  ⟨p.roll τ,p.roll τ.symm,p.roll_left τ,p.roll_left τ.symm⟩

def arrange (S : Finset (Fin B)) (τ : Order B) (y : Stream B n) :=
  p.roll ((route (used y) S).trans τ) y

theorem arrange_visits (S : Finset (Fin B)) (τ : Order B) (y : Stream B n) :
    visits (p.arrange S τ y) = visits y := by
  unfold arrange roll
  split <;> simp [visits_shuffle]

theorem arrange_flux (S : Finset (Fin B)) (τ : Order B) (y : Stream B n) (s : Bool) :
    flux s (p.arrange S τ y) = flux s y := by
  unfold arrange roll
  split <;> simp [flux_shuffle]

theorem arrange_energy (S : Finset (Fin B)) (τ : Order B) (y : Stream B n) :
    energy (p.arrange S τ y) = energy y := by
  unfold arrange roll
  split
  · rename_i h
    exact energy_shuffle _ h.1
  exact rfl

theorem arrange_cheap (S : Finset (Fin B)) (τ : Order B) (y : Stream B n) :
    p.cheap (p.arrange S τ y) ↔ p.cheap y := by
  unfold arrange roll
  split
  · exact p.cheap_shuffle ..
  exact Iff.rfl

theorem arrange_mem {S : Finset (Fin B)} (hS : S.card = p.K) (τ : Order B)
    {y : Stream B n} (h : p.cheap y) : used (p.arrange S τ y) ⊆ S.map τ.toEmbedding := by
  have hu := (card_used y).trans (h.2.1.trans_eq hS.symm)
  intro i hi
  simp only [arrange,roll,ite_eq_left h,shuffle] at hi
  have hm : (route (used y) S).symm (τ.symm i) ∈ used y := by
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have hh := route_mem hu _ hm
  rw [Equiv.apply_symm_apply] at hh
  exact mem_map.mpr ⟨τ.symm i,hh,τ.apply_symm_apply i⟩

end Recipe

end Clock

end Phase
end Ohmic
