module

public import Ohmic.WindAngles
public import Ohmic.WindTwistCS

/-! Free energies at two independent twists in the two sign regimes. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem free_CS {x y z : ℝ} (b : ℝ) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : z^2 ≤ x * y) :
    -Real.log x / b + -Real.log y / b ≤ 2 * (-Real.log z / b) := by
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_mul hx.ne' hy.ne'] at hl
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hb.le
  push_cast at hl
  linarith only [hl]

theorem free_diff (hβ : 0 < β) (hu : u ≤ 0) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (θ φ : ℝ) :
    let F := fun x y => -Real.log (Z (Mwind false N β u ρ t U a) x y) / β
    F θ (-θ) + F (-φ) φ ≤ 2 * F θ φ ∧ F θ (-θ) ≤ F θ θ ∧
    ((∀ j, 0 < ρ j univ) → (∃ i, reachable N β t U a i ∧ Real.sin (θ*i) ≠ 0) →
      F θ (-θ) < F θ θ) := by
  have hp := all_angles N β u ρ t U a hβ.le hN ht ha false
  refine ⟨free_CS β hβ (hp ..) (hp ..) (hp ..) (twist_CS N β u ρ t U a hβ.le hu θ φ),
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (hp θ θ)
      (sign_bound N β u ρ t U a hβ.le hu θ).2)) hβ.le,fun hρ hw => ?_⟩
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log (hp θ θ)
    (strict_bound N β u ρ t U a hβ hu hρ θ hw))) hβ

variable {t a} {W : State V 1 → ℝ}

theorem free_common (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = W m) (θ φ : ℝ) :
    let F := fun x y => -Real.log (Z (Mwind true N β u ρ t W a) x y) / β
    F θ θ + F φ φ ≤ 2 * F θ φ ∧ F θ θ ≤ F θ (-θ) ∧
    ((∀ j, 0 < ρ j univ) → (∃ i, reachable N β t W a i ∧ Real.sin (θ*i) ≠ 0) →
      F θ θ < F θ (-θ)) := by
  have hp := all_angles N β u ρ t W a hβ.le (by omega) ht ha true
  have e := twist_hole N β u ρ hn ht ha hw
  refine ⟨free_CS β hβ (hp ..) (hp ..) (hp ..) ?_,
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (hp θ (-θ))
      (counter_twist N β u ρ hβ hu hn ht ha hw θ))) hβ.le,fun hρ hr => ?_⟩
  · have h := twist_CS N β (-u) ρ t W a hβ.le (neg_nonpos.mpr hu) θ (-φ)
    rw [neg_neg] at h
    rw [e,e,e,mul_pow,mul_mul_mul_comm (Real.exp _) _ (Real.exp _),← sq]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · refine div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log (hp θ (-θ)) ?_)) hβ
    rw [e,neg_neg,e]
    exact mul_lt_mul_of_pos_left
      (strict_bound N β (-u) ρ t W a hβ (neg_nonpos.mpr hu) hρ θ hr) (Real.exp_pos _)

end Ohmic.Fourier
