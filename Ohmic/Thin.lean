module

public import Ohmic.Dilution

/-! From rare vacant sites to uniform conditional edge odds by adding independent deletions. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Thin

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  (H : E → Finset V) (r : ℝ)

def live (t : Finset V) (i : E) := if H i ⊆ t then 1-r else 0

def chance (t : Finset V) (s : Finset E) (i : E) :=
  if i ∈ s then live H r t i else 1 - live H r t i

def lottery (t : Finset V) (s : Finset E) := ∏ i, chance H r t s i

omit [DecidableEq V] in
theorem product (p : E → ℝ) (s : Finset E) :
    (∏ i, if i ∈ s then p i else 1-p i) =
      (∏ i ∈ s, p i) * (∏ i ∈ Finset.univ \ s, (1-p i)) := by
  rw [← prod_sdiff (s₁:=s) (subset_univ s),mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => ite_eq_left hi
  exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2

theorem total (t : Finset V) : ∑ s, lottery H r t s = 1 := by
  simp only [lottery,chance,product]
  simpa using (prod_add (live H r t) (fun i => 1-live H r t i) Finset.univ).symm

variable {r} {H}

omit [Fintype E] in
theorem chance_nn (hr : 0 ≤ r) (hr' : r ≤ 1) (t : Finset V) (s : Finset E) (i : E) :
    0 ≤ chance H r t s i := by
  unfold chance live
  split_ifs <;> linarith

theorem nn (hr : 0 ≤ r) (hr' : r ≤ 1) (t : Finset V) (s : Finset E) :
    0 ≤ lottery H r t s :=
  prod_nonneg fun _ _ => chance_nn hr hr' _ _ _

theorem support {s : Finset E} {t : Finset V} (h : lottery H r t s ≠ 0) {i : E} (hi : i ∈ s) :
    H i ⊆ t := by
  by_contra hn
  exact h (prod_eq_zero (mem_univ i) (by simp [chance,live,hi,hn]))

theorem ratio (hr : 0 ≤ r) (hr' : r ≤ 1/2) {t : Finset V} {s : Finset E} {i : E}
    (hi : i ∉ s) (ht : H i ⊆ t) :
    lottery H r t s ≤ 2*r * lottery H r t (insert i s) := by
  have he : ∏ j ∈ Finset.univ.erase i, chance H r t s j =
      ∏ j ∈ Finset.univ.erase i, chance H r t (insert i s) j :=
    prod_congr rfl fun j hj => by simp [chance,(mem_erase.mp hj).1]
  rw [lottery,lottery,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase Finset.univ (chance H r t (insert i s)) (mem_univ i),he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun j _ => chance_nn hr (by linarith) _ _ _)
  simp only [chance,live,ht,hi,ite_true,ite_false,mem_insert_self]
  nlinarith

def incident (H : E → Finset V) (v : V) := Finset.univ.filter (fun e => v ∈ H e)

theorem add_site (hr : 0 ≤ r) (hr' : r ≤ 1) (v : V) (t : Finset V) (s : Finset E) :
    r ^ (incident H v).card * lottery H r t s ≤ lottery H r (insert v t) s := by
  have he : r ^ (incident H v).card =
      ∏ i : E, if v ∈ H i then r else 1 := by rw [incident,← prod_const,prod_filter]
  rw [he,lottery,lottery,← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by split <;> positivity) (chance_nn hr hr' ..))
    (fun i _ => ?_)
  by_cases hv : v ∈ H i
  · have h : H i ⊆ t → H i ⊆ insert v t := fun ht => ht.trans (Finset.subset_insert ..)
    simp only [hv,ite_true,chance,live]
    split_ifs <;> first | grind | nlinarith
  have heq : H i ⊆ insert v t ↔ H i ⊆ t :=
    ⟨fun h j hj => (mem_insert.mp (h hj)).resolve_left (by rintro rfl; contradiction),
      fun h => h.trans (Finset.subset_insert ..)⟩
  simp [hv,chance,live,heq]

end Thin

end Phase
end Ohmic
