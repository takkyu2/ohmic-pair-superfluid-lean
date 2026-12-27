module

public import Ohmic.Chronology

/-! Write distinct single-particle jumps at specified slots and recover their currents. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n : ℕ} {A : Type} [Fintype A]

def write (B n : ℕ) (s : A → ℕ) (m : A → Mark) (b : Fin B) (k : Fin n) :=
  if h : ∃ i, s i = rank (b,k) then some (m h.choose) else none

variable {s : A → ℕ}

theorem wrote (hs : Function.Injective s) (m : A → Mark) {i : A}
    {z : Stamp B n} (h : s i = rank z) : write B n s m z.1 z.2 = some (m i) := by
  have he : ∃ j, s j = rank z := ⟨i,h⟩
  rw [write,dite_eq_left he,hs (he.choose_spec.trans h.symm)]

theorem read_written {i : Stamp B n} {m : A → Mark} {t : Mark}
    (h : write B n s m i.1 i.2 = some t) : ∃ j, s j = rank i ∧ m j = t := by
  unfold write at h
  split at h
  · rename_i he
    exact ⟨he.choose,he.choose_spec,Option.some.inj h⟩
  contradiction

theorem write_sum {G : Type} [AddCommMonoid G] (hs : Function.Injective s)
    (h : ∀ i, s i < B*n) (m : A → Mark) (f : ℕ → Slot → G) (hn : ∀ j, f j none = 0) :
    ∑ i : Stamp B n, f (rank i) (write B n s m i.1 i.2) = ∑ j, f (s j) (some (m j)) := by
  let t (j : A) := (placed (h j)).choose
  have ht (j) : rank (t j) = s j := (placed (h j)).choose_spec
  have hi : Function.Injective t := fun a b hab => hs (by rw [← ht,hab,ht])
  rw [← sum_subset (subset_univ (univ.image t)) (f:=fun i =>
    f (rank i) (write B n s m i.1 i.2)) ?_,sum_image hi.injOn]
  · exact sum_congr rfl fun j _ => by rw [wrote hs m (ht j).symm,ht j]
  intro i _ hi
  cases hh : write B n s m i.1 i.2 with
  | none => exact hn _
  | some a =>
    obtain ⟨j,hj,_⟩ := read_written (i:=i) hh
    exact (hi (mem_image.mpr ⟨j,mem_univ _,rank_inj ((ht j).trans hj)⟩)).elim

theorem visits_write (hs : Function.Injective s) (h : ∀ i, s i < B*n) (m : A → Mark) :
    visits (write B n s m) = Fintype.card A := by
  have hh := write_sum hs h m (fun _ => deg) (by simp [deg])
  simpa [visits,deg,Fintype.sum_prod_type] using hh

theorem flux_write (hs : Function.Injective s) (h : ∀ i, s i < B*n)
    (m : A → Mark) (a : Bool) : flux a (write B n s m) = ∑ j, hop a (m j) := by
  simpa only [flux,total,Fintype.sum_prod_type,markCharge,Option.elim_some] using
    write_sum hs h m (fun _ => markCharge (hop a)) (by simp [markCharge])

theorem amps_write (hs : Function.Injective s) (h : ∀ i, s i < B*n)
    (m : A → Mark) (a : Bool) (z : Time B n) :
    amps a (write B n s m) z = ∑ j, if s j < elapsed z then hop a (m j) else 0 := by
  rw [amps,cursor_flat]
  exact write_sum hs h m (fun u t => if u < elapsed z then markCharge (hop a) t else 0)
    (by simp [markCharge])

end Clock

end Phase
end Ohmic
