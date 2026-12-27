module

public import Ohmic.HardUniform

/-! Balanced canonical sectors and the vector of all fully paired configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ}

def equal (k : ℕ) : Bool → ℕ := fun _ => k

def Paired (x : Basis V n) : Prop := ∀ i, x.val true i = x.val false i

def Pure (f : Basis V n → ℝ) := (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≠ 0 → Paired x)

theorem Paired.same {x : Basis V n} (h : Paired x) (s : Bool) (i : V) :
    x.val s i = x.val true i := by
  cases s
  · exact (h i).symm
  exact rfl

theorem Paired.live_iff {x : Basis V n} (h : Paired x) (s : Bool) (i j : V) :
    live x s i j ↔ live x true i j := by
  simp only [live,h.same s]

theorem Paired.cost {x : Basis V n} (h : Paired x) : pairs x = n true := by
  rw [← count x true,pairs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : N x false i = N x true i := by simp only [N,h.same false]
  rcases N_bits x true i with h|h <;> simp [he,h]

theorem Pure.cost {f : Basis V n → ℝ} (h : Pure f) (J : V → V → ℝ) :
    (model J n).scalarCost f = (n true:ℝ)*scalarNorm f := by
  rw [scalarCost,scalarNorm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  simp only [model,(h.2 x hx).cost]

theorem exists_bits (hk : k ≤ Fintype.card V) :
    ∃ x : V → Bool, ∑ i, (x i).toNat = k := by
  obtain ⟨s,-,hs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset V).card by simpa using hk)
  refine ⟨fun i => decide (i ∈ s),?_⟩
  have he (i : V) : (decide (i ∈ s)).toNat = if i ∈ s then 1 else 0 := by
    by_cases h : i ∈ s <;> simp [h]
  simp only [he,← Finset.sum_filter]
  simpa using hs

theorem exists_basis (hn : ∀ s, n s ≤ Fintype.card V) : Nonempty (Basis V n) := by
  choose x hx using fun s => exists_bits (hn s)
  exact ⟨⟨x,funext hx⟩⟩

theorem exists_pairs (hk : k ≤ Fintype.card V) :
    ∃ x : Basis V (equal k), Paired x := by
  obtain ⟨x,hx⟩ := exists_bits hk
  exact ⟨⟨fun _ => x,funext fun _ => hx⟩,fun _ => rfl⟩

theorem both_back (x : Basis V n) (i j : V) : both (both x i j) i j = x := by
  apply Subtype.ext
  funext s l
  simp [both_val]

theorem both_sym (x : Basis V n) (i j : V) : both x i j = both x j i := by
  apply Subtype.ext
  funext s l
  rw [both_val,both_val,Equiv.swap_comm]

def flipAt (n : Bool → ℕ) (i j : V) : Equiv.Perm (Basis V n) :=
  ⟨fun x => both x i j,fun x => both x i j,fun x => both_back x i j,fun x => both_back x i j⟩

theorem reindex (f : Basis V n → ℝ) (i j : V) :
    ∑ x, f (both x i j) = ∑ x, f x := Equiv.sum_comp (flipAt n i j) f

theorem Paired.both {x : Basis V n} (h : Paired x) (i j : V) : Paired (Hard.both x i j) := by
  intro l
  rw [both_val,both_val,h _]

def flat (x : Basis V n) : ℝ := if Paired x then 1 else 0

theorem flat_pure : Pure (flat (V:=V) (n:=n)) := by
  constructor
  · intro x
    unfold flat
    split <;> simp
  intro x h
  by_contra hn
  simp [flat,hn] at h

theorem flat_pos (hk : k ≤ Fintype.card V) : 0 < scalarNorm (flat (V:=V) (n:=equal k)) := by
  obtain ⟨x,hx⟩ := exists_pairs hk
  exact scalarNorm_pos (i:=x) (by simp [flat,hx])

theorem flat_move (x : Basis V n) (i j : V) : flat (both x i j) = flat x := by
  have h : Paired (both x i j) ↔ Paired x :=
    ⟨fun h => by simpa only [both_back] using h.both i j,fun h => h.both i j⟩
  simp only [flat,h]

end Ohmic.Fock.Hard
