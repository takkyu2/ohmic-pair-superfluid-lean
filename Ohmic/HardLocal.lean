module

public import Ohmic.HardPieces

/-! Locality of individual moves with respect to a spatial cut. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

def sub (S : Set V) (J : V → V → ℝ) (i j : S) := J i.val j.val

def SplitAt (S : Set V) (J : V → V → ℝ) :=
  ∀ i j, J i j ≠ 0 → (i ∈ S ↔ j ∈ S)

omit [Fintype V] in
theorem graph_sub (hg : Graph J) (S : Set V) : Graph (sub S J) :=
  ⟨fun _ _ => hg.bin ..,fun _ _ => hg.sym ..,fun _ => hg.diag _⟩

variable {S : Set V} {x y : Basis V n} {m : Bool → ℕ}
    [DecidablePred (· ∈ S)] {a b : Basis S m} (s : Bool)

omit [Fintype V] [DecidablePred (· ∈ S)] in
theorem swap_in (i j l : S) :
    (Equiv.swap i j l).val = Equiv.swap i.val j.val l.val := by
  by_cases hi : l=i
  · subst l; simp
  by_cases hj : l=j
  · subst l; simp
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,
    Equiv.swap_apply_of_ne_of_ne (mt Subtype.ext hi) (mt Subtype.ext hj)]

theorem change_in (ha : read S x.val = a.val) (i j : S) :
    read S (change x s i.val j.val).val = (change a s i j).val := by
  funext t l
  by_cases h : t=s
  · subst t
    simp only [read,changed]
    refine Eq.trans ?_ (congrFun (congrFun ha s) (Equiv.swap i j l) |>.trans ?_)
    · simp [read,swap_in]
    congr!
  simpa [read,change,h] using congrFun (congrFun ha t) l

omit [DecidablePred (· ∈ S)] in
theorem change_out {i j : V} (hi : i ∉ S) (hj : j ∉ S) :
    read S (change x s i j).val = read S x.val := by
  funext t l
  have h1 : l.val ≠ i := fun he => hi (he ▸ l.property)
  have h2 : l.val ≠ j := fun he => hj (he ▸ l.property)
  by_cases h : t=s <;> simp [change,read,h,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem both_in (ha : read S x.val = a.val) (i j : S) :
    read S (both x i.val j.val).val = (both a i j).val :=
  change_in false (change_in true ha i j) i j

omit [DecidablePred (· ∈ S)] in
theorem both_out {i j : V} (hi : i ∉ S) (hj : j ∉ S) :
    read S (both x i j).val = read S x.val :=
  (change_out false hi hj).trans (change_out true hi hj)

theorem live_in (ha : read S x.val = a.val) (i j : S) :
    live x s i.val j.val ↔ live a s i j := by
  simp only [live,← ha,read]

theorem factor_in (ha : read S x.val = a.val) (i j : S) :
    factor J x s i.val j.val = factor (sub S J) a s i j := by
  simp only [factor,live_in s ha i j,sub]

theorem preserves (hs : SplitAt S J) (h : hopping J x y ≠ 0) : mark S x = mark S y := by
  obtain ⟨s,-,hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
  obtain ⟨j,-,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have he : change x s i j = y := by by_contra hn; simp [single,point,hn] at hj
  have hJ : J i j ≠ 0 := by by_contra hn; simp [single,factor,hn] at hj
  subst y
  have hh := x.property
  have h' := (change x s i j).property
  rw [totals_cut S] at hh h'
  unfold mark
  by_cases ht : i ∈ S
  · have he := change_out (x:=x) s
      (show i ∉ Sᶜ from not_not.mpr ht)
      (show j ∉ Sᶜ from not_not.mpr ((hs i j hJ).mp ht))
    rw [he] at h' ⊢
    exact Prod.ext (add_right_cancel (hh.trans h'.symm)) rfl
  have he := change_out (x:=x) s ht (mt (hs i j hJ).mpr ht)
  rw [he] at h' ⊢
  exact Prod.ext rfl (add_left_cancel (hh.trans h'.symm))

end Ohmic.Fock.Hard
