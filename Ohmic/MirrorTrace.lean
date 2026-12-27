module

public import Ohmic.MirrorDominated

/-! A strict uniform lower bound for the two-angle path integral. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)
variable {x y : Line V M}
variable [Fintype V] (D E : Data V M)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

omit [MeasurableSingletonClass V] in
theorem blocks_eq (β : ℝ) (N : ℕ) (p : Line V M × Line V M) :
    ∑ m : Duo V M with allowed N m, block s ρ u D E β N m p = value s ρ u D E β N p := by
  rw [sum_eq_single (starts p)]
  · exact ite_eq_left rfl
  · intro m _ hm
    exact ite_eq_right (Ne.symm hm)
  · intro h
    have hn : ¬(number p.1 = N ∧ number p.2 = N) :=
      fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp only [block,value]
    by_cases h₁ : number p.1 = N
    · simp [phased_off E N p.2 (fun h₂ => hn ⟨h₁,h₂⟩)]
    simp [phased_off D N p.1 h₁]

variable [∀ v, IsFiniteMeasure (ρ v)]

theorem block_lower (hβ : 0 ≤ β) (hd : herm D) (he : herm E)
    (N : ℕ) (m : Duo V M) (hm : allowed N m) :
    base s ρ u D E β m ≤ ∫ p, block s ρ u D E β N m p ∂(law D).prod (law E) := by
  have hp : Tendsto (fun k : ℕ => 2^k - 1 : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
  apply ge_of_tendsto ((diagonal_limit s ρ u D E hβ N m hm).comp hp)
  refine .of_forall fun k => ?_
  simp only [Function.comp_apply,Nat.sub_add_cancel (show 1 ≤ 2^k by
    exact Nat.succ_le_of_lt (by positivity))]
  exact slice_lower s ρ u D E hd he hβ k m

theorem trace_lower (hβ : 0 ≤ β) (hd : herm D) (he : herm E) (N : ℕ) :
    ∑ m : Duo V M with allowed N m, base s ρ u D E β m ≤
      ∫ p, value s ρ u D E β N p ∂(law D).prod (law E) := by
  refine (sum_le_sum (fun m hm =>
    block_lower s ρ u D E hβ hd he N m (mem_filter.mp hm).2)).trans_eq ?_
  rw [← integral_finsetSum _ (fun m _ => (block_bm s ρ u D E β N m).int _)]
  simp only [blocks_eq]

end Ohmic.Mirror
