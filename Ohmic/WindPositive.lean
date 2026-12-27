module

public import Ohmic.SliceFill
public import Ohmic.RecoverMean

/-! No lower bound on bath intensity is needed to normalize the mixed response. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem cos_pos (hβ : 0 < β) (hu : u ≤ 0) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (θ : ℝ) :
    0 < response false N β u ρ t U a (C θ) (C θ) := by
  refine (response_psd N β u ρ t U a hβ.le hu (C θ) (cb ..)).lt_of_ne ?_
  intro he
  rw [response,gram_identity β u ρ hβ.le hu] at he
  let D : Slice.Data V M := ⟨β,U,t,a,θ⟩
  have hs := Slice.positive D N ht ha (Slice.fill hN)
  apply hs.ne'
  exact recover β u ρ hβ hu (f:=fun x => C θ (winding a x) * single N β t U x)
    ⟨(cb ..).mul (dressBM ..),he.symm⟩

theorem twist_pos (hβ : 0 < β) (hu : u ≤ 0) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (θ : ℝ) :
    0 < Z (Mwind false N β u ρ t U a) θ (-θ) := by
  rw [same_axis]
  exact add_pos_of_pos_of_nonneg (cos_pos N β u ρ t U a hβ hu hN ht ha θ)
    (response_psd N β u ρ t U a hβ.le hu _ (sb ..))

theorem positive (hβ : 0 < β) (hu : u ≤ 0) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) :
    0 < Z (Mwind false N β u ρ t U a) 0 0 := by
  simpa only [neg_zero] using twist_pos N β u ρ t U a hβ hu hN ht ha 0

theorem normalized_drag (hβ : 0 < β) (hu : u ≤ 0) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    {ℓ volume : ℝ} (hℓ : 0 < ℓ) (hv : 0 < volume) :
    0 ≤ drag (Mwind false N β u ρ t U a) β ℓ volume ∧
    ((∀ j, 0 < ρ j univ) → (∃ w, reachable N β t U a w ∧ w ≠ 0) →
      0 < drag (Mwind false N β u ρ t U a) β ℓ volume) := by
  have hz := positive N β u ρ t U a hβ hu hN ht ha
  rw [drag_eq N β u ρ t U a false ℓ volume hz]
  exact ⟨mul_nonneg (by positivity) (div_nonneg (wind_nonneg N β u ρ t U a hβ hu) hz.le),
    fun hρ hw => mul_pos (by positivity) (div_pos (wind_pos N β u ρ t U a hβ hu hρ hw) hz)⟩

end Ohmic.Fourier
