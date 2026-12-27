module

public import Ohmic.HardOptimal

/-! Iterating the local variational improvement on disjoint edges. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {i j : V} {f : Basis V n → ℝ} {S : Set V} {E : Finset (V×V)} {M : ℝ}

def Separate (i j : V) (e : V × V) :=
  e.1 ≠ i ∧ e.1 ≠ j ∧ e.2 ≠ i ∧ e.2 ≠ j

def Matching (J : V → V → ℝ) (E : Finset (V × V)) :=
  (∀ e ∈ E, J e.1 e.2 = 1) ∧
  (∀ e ∈ E, ∀ d ∈ E, e ≠ d → Separate e.1 e.2 d)

def Pins (S : Set V) (E : Finset (V × V)) (f : Basis V n → ℝ) :=
  ∀ e ∈ E, (e.1 ∈ S → Fixed f e.1) ∧ (e.2 ∈ S → Fixed f e.2)

def bonus (S : Set V) (E : Finset (V × V)) (f : Basis V n → ℝ) :=
  ∑ e ∈ E, benefit S f e.1 e.2

def Ceiling (J : V → V → ℝ) (S : Set V) (E : Finset (V × V)) (n : Bool → ℕ) (M : ℝ) :=
  ∀ f : Basis V n → ℝ, Pure f → Pins S E f → score J f + bonus S E f ≤ M * scalarNorm f

theorem Ceiling.step (h : Lattice J 4) (he : J i j = 1) (hf : Pure f) (hi : i ∈ S)
    (hfi : Fixed f i) (hfj : j ∈ S → Fixed f j) (hE : ∀ e ∈ E, Separate i j e)
    (hs : Pins S E f) (hb : Ceiling J S E n M) :
    score J f + benefit S f i j + bonus S E f ≤ M * scalarNorm f := by
  obtain ⟨a,ha,hc⟩ := optimizer
  have ht : Pins S E (a.turn i j f) := by
    intro d hd
    obtain ⟨h1,h2,h3,h4⟩ := hE d hd
    exact ⟨fun u => a.turn_fixed ((hs d hd).1 u) h1 h2,
           fun v => a.turn_fixed ((hs d hd).2 v) h3 h4⟩
  have he' : bonus S E (a.turn i j f) = bonus S E f := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨h1,h2,h3,h4⟩ := hE d hd
    rw [benefit,benefit,a.diag_away hfi h1 h2 h3 h4,a.norm hfi]
  have hh := hb _ (a.turn_pure hf i j) ht
  rw [he',a.norm hfi] at hh
  exact le_trans (add_le_add (benefit_turn ha hc h he hf hi hfi hfj) le_rfl) hh

theorem matching_bound (h : Lattice J 4)
    (hb : ∀ f : Basis V n → ℝ, Pure f → score J f ≤ M * scalarNorm f)
    (hm : Matching J E) (S : Set V) : Ceiling J S E n M := by
  induction E using Finset.induction_on with
  | empty =>
    intro f hf _
    simpa only [bonus,Finset.sum_empty,add_zero] using hb f hf
  | @insert e E he ih =>
    rcases e with ⟨i,j⟩
    have hin : (i,j) ∈ insert (i,j) E := Finset.mem_insert_self ..
    have sub : E ⊆ insert (i,j) E := Finset.subset_insert ..
    have hE : Matching J E :=
      ⟨fun d hd => hm.1 d (sub hd),fun d hd e' he' => hm.2 d (sub hd) e' (sub he')⟩
    have hsep (d) (hd : d ∈ E) : Separate i j d :=
      hm.2 _ hin d (sub hd) (by rintro rfl; exact he hd)
    have hij : J i j = 1 := hm.1 _ hin
    intro f hf hs
    have hes : Pins S E f := fun d hd => hs d (sub hd)
    have ht := hs _ hin
    rw [bonus,Finset.sum_insert he,← add_assoc]
    change score J f + benefit S f i j + bonus S E f ≤ _
    by_cases hi : i ∈ S
    · exact (ih hE).step h hij hf hi (ht.1 hi) ht.2 hsep hes
    by_cases hj : j ∈ S
    · rw [benefit_sym]
      apply (ih hE).step h ((h.sym j i).trans hij) hf hj (ht.2 hj) ht.1 _ hes
      intro d hd
      obtain ⟨a,b,c,t⟩ := hsep d hd
      exact ⟨b,a,t,c⟩
    simpa [benefit,hi,hj] using ih hE f hf hes

end Ohmic.Fock.Hard
