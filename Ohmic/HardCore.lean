module

public import Ohmic.Excess

/-! Two hard-core species in the canonical ensemble. Only one species can move in a hop. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

abbrev Bits (V : Type) := Bool → V → Bool

def totals (x : Bits V) (s : Bool) : ℕ := ∑ i, (x s i).toNat

abbrev Basis (V : Type) [Fintype V] (n : Bool → ℕ) := {x : Bits V // totals x = n}

def N (x : Basis V n) (s : Bool) (i : V) : ℝ := (x.val s i).toNat

def spin (x : Basis V n) (i : V) := N x true i - N x false i

def pairs (x : Basis V n) := ∑ i, N x true i * N x false i

def change (x : Basis V n) (s : Bool) (i j : V) : Basis V n :=
  ⟨fun r => if r = s then (x.val s) ∘ Equiv.swap i j else x.val r, by
    funext r
    refine Eq.trans ?_ (congrFun x.property r)
    by_cases h : r = s
    · subst r
      simpa [totals] using Equiv.sum_comp (Equiv.swap i j) (fun l => (x.val s l).toNat)
    · simp [totals,h]⟩

def live (x : Basis V n) (s : Bool) (i j : V) : Prop :=
  x.val s i = true ∧ x.val s j = false

def factor (J : V → V → ℝ) (x : Basis V n) (s : Bool) (i j : V) : ℝ :=
  if live x s i j then J i j else 0

def single (J : V → V → ℝ) (x y : Basis V n) (s : Bool) (i j : V) :=
  factor J x s i j * point (change x s i j) y

def hopping (J : V → V → ℝ) (x y : Basis V n) :=
  ∑ s, ∑ i, ∑ j, single J x y s i j

def model (J : V → V → ℝ) (n : Bool → ℕ) : Net V (Basis V n) :=
  ⟨spin,hopping J,pairs⟩

/-- A simple undirected subgraph. Isolated sites are allowed. -/
structure Graph (J : V → V → ℝ) : Prop where
  bin : ∀ i j, J i j = 0 ∨ J i j = 1
  sym : ∀ i j, J i j = J j i
  diag : ∀ i, J i i = 0

theorem count (x : Basis V n) (s : Bool) : ∑ i, N x s i = n s := by
  simpa [N,totals] using congrArg (Nat.cast (R:=ℝ)) (congrFun x.property s)

theorem N_bits (x : Basis V n) (s : Bool) (i : V) : N x s i = 0 ∨ N x s i = 1 := by
  simp only [N]
  cases x.val s i <;> simp

theorem N_mem (x : Basis V n) (s : Bool) (i : V) :
    0 ≤ N x s i ∧ N x s i ≤ 1 := by
  rcases N_bits x s i with h|h <;> simp [h]

theorem pair_bounds (x : Basis V n) : 0 ≤ pairs x ∧ pairs x ≤ n true := by
  refine ⟨Finset.sum_nonneg fun i _ =>
    mul_nonneg (N_mem x true i).1 (N_mem x false i).1,?_⟩
  rw [← count x true]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (N_mem x true i).1 (N_mem x false i).2

theorem size_bound (x : Basis V n) (s) : (n s : ℝ) ≤ Fintype.card V := by
  rw [← count x s]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (N_mem x s i).2)

@[simp] theorem changed (x : Basis V n) (s : Bool) (i j l : V) :
    (change x s i j).val s l = x.val s (Equiv.swap i j l) := by simp [change]

@[simp] theorem unchanged (x : Basis V n) (s : Bool) (i j l : V) :
    (change x s i j).val (!s) l = x.val (!s) l := by simp [change]

theorem reverse (x : Basis V n) (s : Bool) (i j : V) :
    change (change x s i j) s j i = x := by
  apply Subtype.ext
  funext r l
  by_cases h : r = s
  · subst r
    simp [Equiv.swap_comm j i]
  simp [change,h]

@[simp] theorem live_back (x : Basis V n) (s : Bool) (i j : V) :
    live (change x s i j) s j i ↔ live x s i j := by simp [live]

theorem live.ne {x : Basis V n} {s : Bool} {i j : V} (h : live x s i j) : i ≠ j := by
  intro e
  exact Bool.noConfusion (h.1.symm.trans (e.symm ▸ h.2))

theorem single_back (hg : Graph J) (x y : Basis V n) (s : Bool) (i j : V) :
    single J x y s i j = single J y x s j i := by
  by_cases h : change x s i j = y
  · subst y
    simp [single,point,reverse,factor,hg.sym i j]
  have h' : change y s j i ≠ x := fun e => h (e ▸ reverse y s j i)
  simp [single,point,h,h']

theorem hopping_sym (hg : Graph J) (x y : Basis V n) :
    hopping J x y = hopping J y x := by
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [single_back hg x y]
  rw [Finset.sum_comm]

end Ohmic.Fock.Hard
