module

public import Ohmic.Packing

/-! Integrate each center with its neighbors and pay a single quadratic cost on the boundary. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {U : Finset V} {i j : V}

def part (H : E → Finset V) (U : Finset V) (i : V) :=
  univ.filter (fun x => owner H U x = i)

def internal (H : E → Finset V) (U : Finset V) (i : V) :=
  if i ∈ U then Thin.incident H i else ∅

def quotient (H : E → Finset V) (U : Finset V) (e : E) := (H e).image (owner H U)

omit [DecidableEq E] in
theorem center (hu : Separated H U) (hi : i ∈ U) : part H U i = ball H i := by
  ext j
  simp only [part,mem_filter,mem_univ,true_and]
  refine ⟨fun h => ?_,fun h => own hu hi h⟩
  rcases owns h with h|⟨rfl,_⟩
  · exact h.2
  exact in_ball ..

omit [DecidableEq E] in
theorem single (hi : i ∉ U) : part H U i ⊆ {i} := by
  intro j hj
  rcases owns (mem_filter.mp hj).2 with h|⟨rfl,_⟩
  · exact (hi h.1).elim
  exact mem_singleton_self _

omit [Fintype V] [DecidableEq E] in
theorem priv (hu : Separated H U) (hne : i ≠ j) :
    Disjoint (Thin.incident (quotient H U) j) (internal H U i) := by
  by_cases hi : i ∈ U
  · rw [internal,ite_eq_left hi]
    refine disjoint_left.mpr fun e he h => ?_
    obtain ⟨x,hx,hx'⟩ := mem_image.mp (mem_filter.mp he).2
    exact hne ((own hu hi (side (mem_filter.mp h).2 hx)).symm.trans hx')
  simp [internal,hi]

def chunk (H : E → Finset V) (U : Finset V) (F : V → (E → Ω) → ℝ) (v : V) (x : E → Ω) :=
  ∏ i ∈ part H U v, F i x

omit [DecidableEq E] in
theorem local_chunk {F : V → (E → Ω) → ℝ} (hf : ∀ i, Uses (Thin.incident H i) (F i))
    (U : Finset V) (v : V) : Uses (Thin.incident (quotient H U) v) (chunk H U F v) := by
  intro x y he
  unfold chunk
  refine prod_congr rfl fun i hi => hf i _ _ fun e he' => he e ?_
  exact mem_filter.mpr ⟨mem_univ e,mem_image.mpr ⟨i,(mem_filter.mp he').2,(mem_filter.mp hi).2⟩⟩

omit [DecidableEq E] in
theorem chunks (H : E → Finset V) (U : Finset V) (F : V → (E → Ω) → ℝ) (x : E → Ω) :
    (∏ v, chunk H U F v x) = ∏ i, F i x := by
  exact Finset.prod_fiberwise univ (owner H U) (fun i => F i x)

variable [Fintype Ω] [Nonempty Ω]

def cooked (H : E → Finset V) (U : Finset V) (F : V → (E → Ω) → ℝ) (i : V) :=
  smooth (internal H U i) (chunk H U F i)

theorem grouped {F : V → (E → Ω) → ℝ} (hc : ∀ e, (H e).card ≤ 2)
    (hf : ∀ i, Uses (Thin.incident H i) (F i)) (hn : ∀ i y, 0 ≤ F i y)
    (hu : Separated H U) :
    mean (fun x => ∏ i, F i x) ≤ ∏ i, rms (cooked H U F i) := by
  simp_rw [← chunks H U F]
  rw [integrate_private (local_chunk hf U) (fun _ _ => priv hu)]
  exact product_bound (H:=quotient H U) (fun e => card_image_le.trans (hc e))
    univ (cooked H U F) (fun _ _ => smooth_nn _ fun _ => prod_nonneg fun i _ => hn i _)
    (fun i => ((local_chunk hf U i).smooth (t:=internal H U i)).mono sdiff_subset)

theorem cooked_eq {F : V → (E → Ω) → ℝ} (hi : i ∉ U) :
    cooked H U F i = F i ∨ cooked H U F i = fun _ => 1 := by
  have hm := single (H:=H) hi
  rw [cooked,internal,ite_eq_right hi]
  by_cases hx : i ∈ part H U i
  · have he : part H U i = {i} := Subset.antisymm hm (singleton_subset_iff.mpr hx)
    exact Or.inl (funext fun x => by simp [smooth_none,chunk,he])
  have he : part H U i = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    hx (mem_singleton.mp (hm hy) ▸ hy)
  exact Or.inr (funext fun x => by simp [smooth_none,chunk,he])

end Tensor

end Phase
end Ohmic
