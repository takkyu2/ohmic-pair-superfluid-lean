module

public import Ohmic.Doublet

/-! Regular windows force disjoint neutral pulses at the center. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {B n K : ℕ} {H : E → Finset V} {A : E → V → ℤ} {v : V}
    {x : E → Stream B n}

/-- Local event on the center edges, read without the outer coordinates. -/
structure Typical (H : E → Finset V) (v : V) (K : ℕ) (x : E → Stream B n) : Prop where
  clean : ∀ e ∈ Thin.incident H v, paired (x e)
  separate : (Thin.incident H v : Set E).Pairwise (fun e f => Disjoint (used (x e)) (used (x f)))
  few : ∑ e ∈ Thin.incident H v, visits (x e) ≤ K

theorem typical_of_regular (ha : Linked H A) (hc : ∀ e, (H e).card = 2)
    (hi : Function.Injective H)
    (hr : ¬rare H A id K (ball H v) x) : Typical H v K x := by
  let u := ball H v
  let s := touching H u
  let y := Tensor.restrict s x
  have hs : ∀ b, ¬irregular (inc (inner H A u)) (pack y b) :=
    fun b hb => hr (Or.inl ⟨b,hb⟩)
  have hn : count (pack y) ≤ K := le_of_not_ge (fun h => hr (Or.inr h))
  have he (e : E) (he : e ∈ Thin.incident H v) : paired (x e) :=
    fun b => isolated ha hc hi u y b (hs b) ⟨e,side_sub _ _ he⟩
      (fun _ hk => side (mem_filter.mp he).2 hk)
  refine ⟨he,?_,?_⟩
  · intro e h₁ f h₂ hne
    refine disjoint_left.mpr fun b h₃ h₄ => ?_
    have h₅ := (he e h₁ b).two (mem_filter.mp h₃).2
    have h₆ := (he f h₂ b).two (mem_filter.mp h₄).2
    let i : s := ⟨e,side_sub _ _ h₁⟩
    let j : s := ⟨f,side_sub _ _ h₂⟩
    have h₇ : marks (y i b) + marks (y j b) ≤ number (pack y b) := by
      rw [number_pack,← add_sum_erase _ _ (mem_univ i)]
      exact Nat.add_le_add_left (single_le_sum (f:=fun k => marks (y k b))
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h.symm),
          mem_univ j⟩)) _
    change marks (x e b) + marks (x f b) ≤ _ at h₇
    rw [h₅,h₆] at h₇
    exact hs b (Or.inl (by omega))
  rw [count_pack] at hn
  refine le_trans (sum_le_sum_of_subset (f:=fun i => visits (x i)) (side_sub H v)) ?_
  rw [← sum_attach]
  exact hn

theorem typical_of_lift {Ω : Type} {π : Ω → Stream B n} {z : E → Ω} (ha : Linked H A)
    (hc : ∀ e, (H e).card = 2) (hi : Function.Injective H)
    (hr : ¬rare H A π K (ball H v) z) : Typical H v K (π ∘ z) :=
  typical_of_regular ha hc hi hr

def occupied (H : E → Finset V) (v : V) (x : E → Stream B n) :=
  (Thin.incident H v).biUnion fun e => used (x e)

omit [DecidableEq E] in
theorem Typical.limit (h : Typical H v K x) : (occupied H v x).card ≤ K :=
  card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_used _)).trans h.few)

omit [DecidableEq E] in
theorem Typical.zero (h : Typical H v K x) (ha : Linked H A) (a : Time B n)
    (hz : a.1 ∉ occupied H v x) : path A signal v x a = 0 := by
  rw [path,incident_sum ha]
  refine sum_eq_zero fun e he => ?_
  rw [used_signal (h.clean e he) (a:=a) (fun h' => hz
    (mem_biUnion.mpr ⟨e,he,h'⟩)),zero_mul]

omit [DecidableEq E] in
theorem Typical.split (h : Typical H v K x) (ha : Linked H A) (a : Time B n) :
    (path A signal v x a : ℝ) ^ 2 =
      ∑ e ∈ Thin.incident H v, (signal (x e) a : ℝ) ^ 2 * (A e v : ℝ)^2 := by
  simp only [path,incident_sum ha,Int.cast_sum,Int.cast_mul,sq,sum_mul,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_eq_single_of_mem e he]
  · ring
  intro f hf hne
  have hd := h.separate he hf (Ne.symm hne)
  by_cases he' : a.1 ∈ used (x e)
  · rw [used_signal (h.clean f hf) (a:=a) (disjoint_left.mp hd he')]
    simp
  rw [used_signal (h.clean e he) he']
  simp

end Clock

end Phase
end Ohmic
