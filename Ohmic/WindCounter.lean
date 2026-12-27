module

public import Ohmic.WindPositive

/-! The particle–hole prefactor cancels from the common-bath drag. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V 1 → ℝ) (a : V × V → ℤ)

theorem counter_pd (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m)
    (hρ : ∀ j, 0 < ρ j univ) (S : Finset ℤ) (c : ℤ → ℝ)
    (h : ∃ w ∈ S, reachable N β t U a w ∧ c w ≠ 0) :
    0 < quad (fun w v => Mwind true N β u ρ t U a w (-v)) S c := by
  have he := mul_pos (Real.exp_pos (-(β*u)*N))
    (gram_pd N β (-u) ρ t U a hβ (neg_nonpos.mpr hu) hρ S c h)
  simp only [quad,Finset.mul_sum] at he ⊢
  simpa only [counter_identity β u ρ hn ht ha hw,
    mul_left_comm (c _ * c _) (Real.exp _)] using he

theorem counter_pos (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m) (θ : ℝ) :
    0 < Z (Mwind true N β u ρ t U a) θ θ := by
  rw [twist_hole N β u ρ hn ht ha hw]
  exact mul_pos (Real.exp_pos _)
    (twist_pos N β (-u) ρ t U a hβ (neg_nonpos.mpr hu) (by omega) ht ha θ)

theorem drag_hole (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m) (ℓ volume : ℝ) :
    drag (Mwind true N β u ρ t U a) β ℓ volume =
      -drag (Mwind false N β (-u) ρ t U a) β ℓ volume := by
  have hz := counter_pos N β u ρ t U a hβ hu hn ht ha hw 0
  have hn' := positive N β (-u) ρ t U a hβ (neg_nonpos.mpr hu) (by omega) ht ha
  have he : response false N β (-u) ρ t U a Int.cast (fun w => ((-w:ℤ):ℝ)) =
      -response false N β (-u) ρ t U a Int.cast Int.cast := by
    simp only [response,form,Int.cast_neg,neg_mul,mul_neg,integral_neg]
  rw [drag_eq N β u ρ t U a true _ _ hz,drag_eq N β (-u) ρ t U a false _ _ hn',
    response_hole β u ρ hn ht ha hw,he,twist_hole N β u ρ hn ht ha hw,neg_zero,
    mul_div_mul_left _ _ (Real.exp_pos _).ne',neg_div,mul_neg]

theorem normalized_counter (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m)
    {ℓ volume : ℝ} (hℓ : 0 < ℓ) (hv : 0 < volume) :
    drag (Mwind true N β u ρ t U a) β ℓ volume ≤ 0 ∧
    ((∀ j, 0 < ρ j univ) → (∃ w, reachable N β t U a w ∧ w ≠ 0) →
      drag (Mwind true N β u ρ t U a) β ℓ volume < 0) := by
  rw [drag_hole N β u ρ t U a hβ hu hn ht ha hw]
  have h := normalized_drag N β (-u) ρ t U a hβ (neg_nonpos.mpr hu) (by omega) ht ha hℓ hv
  exact ⟨neg_nonpos.mpr h.1,fun hρ he => neg_neg_of_pos (h.2 hρ he)⟩

end Ohmic.Fourier
