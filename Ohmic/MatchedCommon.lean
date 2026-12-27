module

public import Ohmic.Common

/-! Complementary diagonal actions in the two species may differ by a constant. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Matched

open Classical

variable {V : Type}

def commonMatrix [Fintype V] [MeasurableSpace V] (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ)
    (t : V × V → ℝ) (U W : State V 1 → ℝ) (a : V × V → ℤ) (w v : ℤ) : ℝ :=
  form (paths V 1 (rate 1 β t)) (influence true β u ρ)
    (sector N β t U a w) (sector N β t W a v)

variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {N : ℕ} (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    {t : V × V → ℝ} {U W : State V 1 → ℝ} {a : V × V → ℤ} {c : ℝ}

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem single (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = U m + c)
    (x : Line V 1) :
    Ohmic.single N β t W (hole x) = Real.exp (-(β*c)) * Ohmic.single N β t U x := by
  have en := number_hole x
  have eq : number (hole x) = N ↔ number x = N := by omega
  unfold Ohmic.single
  simp only [legal_hole_iff, eq]
  split
  · rename_i h
    have he : ∀ s, W (state (hole x) s) = U (state x s) + c := by
      intro s
      rw [state_hole h.1]
      apply hw
      have hc := particle_count h.1 s
      rw [h.2] at hc
      unfold occ at hc
      exact_mod_cast hc
    have hi : Integrable (fun s => U (state x s)) unitTime :=
      (((BM.finite U).comp state_meas).comp (measurable_prodMk_left (x:=x))).int unitTime
    simp only [he,hard_core_boson h.1,hard_core_boson (legal_hole h.1)]
    rw [integral_add hi (integrable_const c),integral_const,probReal_univ,one_smul,
      ← mul_assoc, ← Real.exp_add]
    simp only [hole,ht]
    congr 2
    ring
  · exact (mul_zero _).symm

theorem identity (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = U m + c)
    (w v : ℤ) :
    commonMatrix N β u ρ t U W a w (-v) =
    Real.exp (-(β*u) * N - β*c) * Mwind false N β (-u) ρ t U a w v := by
  unfold commonMatrix Mwind form
  rw [hole_prod,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [sector,winding_hole _ ha,single β hn ht hw,neg_inj]
  by_cases hx : Ohmic.single N β t U p.1 = 0
  · simp [hx]
  by_cases hy : Ohmic.single N β t U p.2 = 0
  · simp [hy]
  obtain ⟨hl,hc⟩ := single_support β hx
  rw [influence_hole β u ρ hl (single_support β hy).1,hc,sub_eq_add_neg,Real.exp_add]
  split_ifs <;> ring

end Ohmic.Matched
