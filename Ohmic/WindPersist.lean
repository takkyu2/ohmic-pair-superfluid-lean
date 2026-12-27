module

public import Ohmic.WindDrag

/-! Strict drag persists at small positive contact energy at fixed volume and temperature. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem persist (hβ : 0 < β) (hρ : ∀ j, 0 < ρ j univ)
    (h : ∃ w, reachable N β t U a w ∧ w ≠ 0) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < Z (Mwind false N β v ρ t U a) 0 0 ∧
      ∀ ℓ volume : ℝ, 0 < ℓ → 0 < volume → 0 < drag (Mwind false N β v ρ t U a) β ℓ volume := by
  have hf := singleBM N β t U
  have hg : BM (fun x => (winding a x:ℝ)*single N β t U x) := by
    simpa using momentBM N β t U a 1 (by decide)
  have hw := wind_pos N β 0 ρ t U a hβ le_rfl hρ h
  have hz : 0 < Z2 N N β 0 ρ t U := by
    obtain ⟨w,hr,-⟩ := h
    simpa only [response,one_mul,Z2] using response_strict N β 0 ρ t U a hβ le_rfl hρ
      (fun _ => 1) ((BM.const _).mul hf) _ hr one_ne_zero
  let μ := paths V M (rate M β t)
  filter_upwards [(contact_limit β ρ hβ.le hf hf μ).eventually (lt_mem_nhds hz),
    (contact_limit β ρ hβ.le hg hg μ).eventually (lt_mem_nhds hw)] with v hz' hw'
  have hp : 0 < Z (Mwind false N β v ρ t U a) 0 0 := by rw [total]; exact hz'
  refine ⟨hp,fun ℓ volume hℓ hv => ?_⟩
  rw [drag_eq N β v ρ t U a false ℓ volume hp]
  exact mul_pos (div_pos (sq_pos_of_pos hℓ) (mul_pos hβ hv)) (div_pos hw' hp)

end Ohmic.Fourier
