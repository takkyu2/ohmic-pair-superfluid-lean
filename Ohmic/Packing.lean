module

public import Ohmic.Activity
public import Ohmic.Condition

/-! Packing a positive fraction of disjoint closed stars on an arbitrary graph of degree at most six. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {V E : Type} [DecidableEq V] [Fintype E]
  {H : E → Finset V} {S U : Finset V} {v w : V}

def ball (H : E → Finset V) (v : V) :=
  insert v ((Thin.incident H v).biUnion H)

theorem in_ball (H : E → Finset V) (v : V) : v ∈ ball H v := mem_insert_self ..

theorem side {e : E} (h : v ∈ H e) (k : w ∈ H e) : w ∈ ball H v :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,k⟩)

theorem exchange (h : v ∈ ball H w) : w ∈ ball H v := by
  rcases mem_insert.mp h with rfl|h
  · exact in_ball ..
  obtain ⟨e,he,h⟩ := mem_biUnion.mp h
  exact side h (mem_filter.mp he).2

theorem ball_card (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (i : V) : (ball H i).card ≤ 7 := by
  have he : ball H i = insert i (near H i) := by
    ext j
    simp [ball,near]
  rw [he]
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((near_bound hc i).trans (hz i)) _)

def halo (H : E → Finset V) (S : Finset V) := S.biUnion (ball H)

theorem halo_card (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (S : Finset V) : (halo H S).card ≤ 7*S.card :=
  card_biUnion_le.trans (by simpa [mul_comm] using sum_le_sum (s:=S) (g:=fun _ => 7) fun i _ => ball_card hc hz i)

theorem self_halo : S ⊆ halo H S := fun i hi => mem_biUnion.mpr ⟨i,hi,in_ball ..⟩

def Separated (H : E → Finset V) (U : Finset V) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (ball H i) (ball H j)

theorem packing (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (S : Finset V) : ∃ U ⊆ S, Separated H U ∧ S.card ≤ 49*U.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|⟨v,hv⟩
    · exact ⟨∅,Subset.refl _,by simp [Separated],by simp⟩
    let B := halo H (ball H v)
    have hb : v ∈ B := self_halo (in_ball ..)
    have hs : S \ B ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 hb⟩
    obtain ⟨U,hu,hsep,hcard⟩ := ih _ hs
    have hnot : v ∉ U := fun hv => (mem_sdiff.mp (hu hv)).2 hb
    have hd (i : V) (hi : i ∈ U) : Disjoint (ball H v) (ball H i) :=
      disjoint_left.mpr fun j hj hk =>
        (mem_sdiff.mp (hu hi)).2 (mem_biUnion.mpr ⟨j,hj,exchange hk⟩)
    refine ⟨insert v U,insert_subset hv (hu.trans sdiff_subset),?_,?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | h
      · exact hd j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
      rcases mem_insert.mp hj with rfl | k
      · exact (hd _ h).symm
      exact hsep _ h _ k hij
    rw [card_insert_of_notMem hnot]
    have hp : B.card ≤ 49 := (halo_card hc hz _).trans
      (Nat.mul_le_mul_left 7 (ball_card hc hz v))
    have ht : S ⊆ S \ B ∪ B := by intro i hi; simp; tauto
    have hh := (card_le_card ht).trans (card_union_le _ _)
    omega

def owner (H : E → Finset V) (U : Finset V) (i : V) :=
  if h : ∃ x ∈ U, i ∈ ball H x then h.choose else i

theorem own (hu : Separated H U) (hv : v ∈ U) (hw : w ∈ ball H v) :
    owner H U w = v := by
  have h : ∃ x ∈ U, w ∈ ball H x := ⟨v,hv,hw⟩
  rw [owner,dite_eq_left h]
  by_contra e
  exact disjoint_left.mp (hu _ h.choose_spec.1 _ hv e) h.choose_spec.2 hw

theorem owns (h : owner H U v = w) : (w ∈ U ∧ v ∈ ball H w) ∨ (v = w ∧ v ∉ halo H U) := by
  subst w
  unfold owner
  split
  · next he => exact Or.inl he.choose_spec
  · next he => exact Or.inr ⟨rfl,mt mem_biUnion.mp he⟩

end Tensor

end Phase
end Ohmic
