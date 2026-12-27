module

public import Ohmic.WindMatrix

/-! The exact positive-definiteness criterion for any positive multiple of a winding section. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Section

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

omit [MeasurableSingletonClass V] [∀ j, IsFiniteMeasure (ρ j)] in
theorem zero {w : ℤ} (hw : ¬reachable N β t U a w) (v : ℤ) :
    Mwind false N β u ρ t U a w v = 0 := by
  have hz : ∀ᵐ x ∂paths V M (rate M β t), sector N β t U a w x = 0 := by
    rw [ae_iff]
    exact nonpos_iff_eq_zero.mp (not_lt.mp hw)
  unfold Mwind form
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with p hp
  change sector N β t U a w p.1 = 0 at hp
  rw [hp,zero_mul,zero_mul]
  rfl

theorem principal_scaled (hβ : 0 < β) (hu : u ≤ 0) (S : Finset ℤ)
    (K : ℤ → ℤ → ℝ) {r : ℝ} (hr : 0 < r)
    (he : ∀ i j, K i j = r * Mwind false N β u ρ t U a i j) :
    conclusion K S (reachable N β t U a) (∀ j, 0 < ρ j univ) := by
  have hq (c : ℤ → ℝ) : quad K S c = r * quad (Mwind false N β u ρ t U a) S c := by
    simp only [quad,he,Finset.mul_sum,mul_left_comm (c _ * c _) r]
  apply classify
  · intro i j
    simp only [he,Mwind,gram_identity β u ρ hβ.le hu]
    exact congrArg (r * ·) (form_swap Gram.gauss_symm)
  · intro c
    rw [hq]
    exact mul_nonneg hr.le (gram_psd N β u ρ t U a hβ hu S c)
  · intro hρ c hc
    rw [hq]
    exact mul_pos hr (gram_pd N β u ρ t U a hβ hu hρ S c hc)
  · intro i hi j
    rw [he,zero N β u ρ t U a hi,mul_zero]

end Ohmic.Section
