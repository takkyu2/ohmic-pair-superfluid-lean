module

public import Ohmic.HardNeutral

/-! Canonical occupations on a disjoint union, split by both local particle counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

abbrev Counts := (Bool → ℕ) × (Bool → ℕ)

def read (S : Set V) (x : Bits V) : Bits S := fun s i => x s i.val

def mark (S : Set V) (x : Basis V n) : Counts :=
  (totals (read S x.val),totals (read Sᶜ x.val))

def marks (S : Set V) (n : Bool → ℕ) := Finset.univ.image (mark (n:=n) S)

abbrev Fiber (S : Set V) (n : Bool → ℕ) (k : Counts) := {x : Basis V n // mark S x = k}

def left (S : Set V) {k : Counts} (x : Fiber S n k) : Basis S k.1 :=
  ⟨read S x.val.val,congrArg Prod.fst x.property⟩

def right (S : Set V) {k : Counts} (x : Fiber S n k) : Basis (Sᶜ : Set V) k.2 :=
  ⟨read Sᶜ x.val.val,congrArg Prod.snd x.property⟩

def separate (S : Set V) {k : Counts} (x : Fiber S n k) := (left S x,right S x)

theorem mark_mem (S : Set V) (x : Basis V n) : mark S x ∈ marks S n :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem marked (S : Set V) {k : Counts} (hk : k ∈ marks S n) :
    Nonempty (Fiber S n k) := by
  obtain ⟨x,-,hx⟩ := Finset.mem_image.mp hk
  exact ⟨x,hx⟩

omit [Fintype V] in
theorem read_inj (S : Set V) {x y : Bits V} :
    x=y ↔ read S x = read S y ∧ read Sᶜ x = read Sᶜ y := by
  refine ⟨by rintro rfl; simp,?_⟩
  rintro ⟨h,g⟩
  funext s i
  by_cases hi : i ∈ S
  · exact congrFun (congrFun h s) ⟨i,hi⟩
  exact congrFun (congrFun g s) ⟨i,hi⟩

theorem basis_eq (S : Set V) {k : Counts} (x y : Fiber S n k) :
    x.val = y.val ↔ left S x = left S y ∧ right S x = right S y := by
  simp only [← Subtype.val_inj]
  exact read_inj S

theorem sum_cut {R : Type} [AddCommMonoid R] (S : Set V) (f : V → R) :
    (∑ i, f i) = (∑ i : S, f i.val) + (∑ i : (Sᶜ : Set V), f i.val) := by
  rw [← (Equiv.Set.sumCompl S).sum_comp,Fintype.sum_sum_type]
  rfl

theorem totals_cut (S : Set V) (x : Bits V) :
    totals x = totals (read S x) + totals (read Sᶜ x) := by
  funext s
  exact sum_cut S (fun i => (x s i).toNat)

theorem joined (S : Set V) (k : Counts) (hk : k ∈ marks S n) :
    Function.Surjective (separate (n:=n) (k:=k) S) := by
  obtain ⟨z⟩ := marked S hk
  have h : k.1+k.2 = n := by
    have h1 : totals (read S z.val.val) = k.1 := (left S z).property
    have h2 : totals (read Sᶜ z.val.val) = k.2 := (right S z).property
    rw [← h1,← h2,← totals_cut,z.val.property]
  rintro ⟨x,y⟩
  let a : Bits V := fun s i =>
    if hi : i ∈ S then x.val s ⟨i,hi⟩ else y.val s ⟨i,hi⟩
  have hx : read S a = x.val := by funext s i; simp [read,a,i.property]
  have hy : read Sᶜ a = y.val := by
    funext s i; simp [read,a,show i.val ∉ S from i.property]
  let b : Basis V n := ⟨a, by rw [totals_cut S,hx,hy,x.property,y.property,h]⟩
  have he : mark S b = k := by simp [mark,b,hx,hy,x.property,y.property]
  exact ⟨⟨b,he⟩,Prod.ext (Subtype.ext hx) (Subtype.ext hy)⟩

theorem pairs_split (S : Set V) {k : Counts} (x : Fiber S n k) :
    pairs x.val = pairs (left S x) + pairs (right S x) := sum_cut S _

end Ohmic.Fock.Hard
