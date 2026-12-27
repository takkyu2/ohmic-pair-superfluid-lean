module

public import Ohmic.Orientation

/-! Simple periodic edges have degree at most twice the dimension and no triangles for side at least four. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {V E I : Type} [DecidableEq V] [Fintype E] [Fintype I] [DecidableEq I]
    {n : ℕ} {b : E → V × V} {dir : E → I} {π : I → V → Coord n}

namespace Axes
variable (h : Axes n b dir π)
include h

theorem neighbour {x v : V} (hx : x ∈ ball (corners b) v) (hn : x ≠ v) :
    shade π x - shade π v = 1 ∨ shade π x - shade π v = -1 := by
  obtain ⟨e,he,h'⟩ := mem_biUnion.mp ((mem_insert.mp hx).resolve_left hn)
  rcases mem_corners.mp h' with rfl|rfl <;>
    rcases mem_corners.mp (mem_filter.mp he).2 with rfl|rfl
  · contradiction
  · exact .inr (by rw [← neg_sub,h.color])
  · exact .inl (h.color e)
  contradiction

theorem triangles : NoTriangle (corners b) := by
  intro v e he
  have hv : v ∉ corners b e := fun hv => he (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have hf : (b e).1 ∈ ball (corners b) v → (b e).2 ∉ ball (corners b) v := by
    intro hx hy
    have h₁ := h.neighbour hx (fun hh => hv (mem_corners.mpr (Or.inl hh.symm)))
    have h₂ := h.neighbour hy (fun hh => hv (mem_corners.mpr (Or.inr hh.symm)))
    have hh := h.color e
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · apply step_nz n; linear_combination -h₁+h₂-hh
    · apply triple_nz n; linear_combination -h₁+h₂-hh
    · apply step_nz n; linear_combination h₁-h₂+hh
    apply step_nz n; linear_combination -h₁+h₂-hh
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨h₁,hx⟩ := mem_inter.mp hx
  obtain ⟨h₂,hy⟩ := mem_inter.mp hy
  rcases mem_corners.mp hx with rfl|rfl <;> rcases mem_corners.mp hy with rfl|rfl
  · rfl
  · exact (hf h₁ h₂).elim
  · exact (hf h₂ h₁).elim
  rfl

theorem degree (v : V) :
    (Thin.incident (corners b) v).card ≤ Fintype.card I * 2 := by
  let f (e : E) := (dir e,decide (v = (b e).1))
  have hf : Set.InjOn f (Thin.incident (corners b) v : Set E) := by
    intro e he e' he' heq
    have hd : dir e = dir e' := congrArg Prod.fst heq
    have h₁ : v = (b e).1 ↔ v = (b e').1 := by
      simpa [f] using congrArg Prod.snd heq
    by_cases hv : v = (b e).1
    · exact h.left (Prod.ext (hv.symm.trans (h₁.mp hv)) hd)
    have hx := (mem_corners.mp (mem_filter.mp he).2).resolve_left hv
    have hy := (mem_corners.mp (mem_filter.mp he').2).resolve_left (mt h₁.mpr hv)
    exact h.right (Prod.ext (hx.symm.trans hy) hd)
  exact (card_le_card_of_injOn f (fun i _ => mem_univ (f i)) hf).trans_eq
    (by simp)

theorem wires (hi : Fintype.card I ≤ 3) : Wires (corners b) (flowCharge b) := by
  refine ⟨h.link,h.unit,fun e => ?_,h.simple,h.triangles,fun v => (h.degree v).trans (by omega)⟩
  simp [corners,h.proper e]

end Axes

end Clock.Dyson

end Phase
end Ohmic
