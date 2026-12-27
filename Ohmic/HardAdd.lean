module

public import Ohmic.HardReservoir

/-! Spatial additivity with separate particle constraints for both species. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V]
    {S : Set V} {k : Counts} {p t u U : ℝ}

def microSum (J : V → V → ℝ) (S : Set V) (p t U : ℝ) (k : Counts) :=
  (model (sub S J) k.1).bottom p t U + (model (sub Sᶜ J) k.2).bottom p t U

theorem micro_min [Nonempty (Basis V n)] (hg : Graph J) (hs : SplitAt S J)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hu : 0 ≤ U) :
    Least (marks S n) (microSum J S p t U) ((model J n).bottom p t U) := by
  apply (sharp_micro (graph_reg hg n) p ht hu).sectors _ (fun x => mark S x.1)
    (fun x => mark_mem S x.1)
  · intro x y h
    have h' : x.1 ≠ y.1 := fun he => h (congrArg (mark S) he)
    have he : hopping J x.1 y.1 = 0 := by by_contra hh; exact h (preserves hs hh)
    simp [normK,microK,model,h',he]
  intro k hk
  obtain ⟨x⟩ := marked S hk
  let : Nonempty (Basis S k.1) := ⟨left S x⟩
  let : Nonempty (Basis (Sᶜ : Set V) k.2) := ⟨right S x⟩
  have h := (sharp_micro (graph_reg (graph_sub hg S) k.1) p ht hu).prod
    (sharp_micro (graph_reg (graph_sub hg Sᶜ) k.2) p ht hu)
  unfold microSum
  apply h.via (pieces S) (pieces_surj S p hk)
  · exact fun i j => norm_cut hp i j
  · exact fun i j => form_cut hp hs i j t U

def Accurate (J : V → V → ℝ) (n : Bool → ℕ) (p t u ε : ℝ) :=
  |(model J n).bottom p t (u*A p t) - A p t*(model J n).effectiveEdge u| ≤
    A p t*ε*(Fintype.card V:ℝ)

def pop (n : Bool → ℕ) := (n true:ℝ)+n false

theorem pop_nn (n : Bool → ℕ) : 0 ≤ pop n := by unfold pop; positivity

def PerParticle (J : V → V → ℝ) (n : Bool → ℕ) (p t u ε : ℝ) :=
  |(model J n).bottom p t (u*A p t) - A p t*(model J n).effectiveEdge u| ≤
    A p t*ε*pop n

theorem join_accurate [Nonempty (Basis V n)] (hg : Graph J) (hs : SplitAt S J)
    (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u) {ε : ℝ}
    (hl : ∀ m, ∀ [Nonempty (Basis S m)], PerParticle (sub S J) m p t u ε)
    (hr : ∀ m, ∀ [Nonempty (Basis (Sᶜ : Set V) m)], PerParticle (sub Sᶜ J) m p t u ε) :
    PerParticle J n p t u ε := by
  have ha := A_pos hp ht
  apply (micro_min (n:=n) hg hs (by linarith : 0 ≤ p) ht.le (mul_nonneg hu ha.le)).compare
    (effective_min hg hs hu) ha.le
  intro k hk
  obtain ⟨x⟩ := marked S hk
  let : Nonempty (Basis S k.1) := ⟨left S x⟩
  let : Nonempty (Basis (Sᶜ : Set V) k.2) := ⟨right S x⟩
  have h1 := hl k.1
  have h2 := hr k.2
  have he : n = k.1 + k.2 := by
    rw [← (left S x).property,← (right S x).property]
    exact x.val.property.symm.trans (totals_cut S x.val.val)
  have hc : pop n = pop k.1 + pop k.2 := by
    simp only [he,pop,Pi.add_apply,Nat.cast_add]
    ring
  rw [microSum,effectiveSum,mul_add,add_sub_add_comm,hc,mul_add]
  exact (abs_add_le ..).trans (add_le_add h1 h2)

end Ohmic.Fock.Hard
