module

public import Ohmic.Winding
public import Ohmic.Conservation

/-! Traces at unequal fillings and the sign of the bare coupling. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical Bath

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V]

def Z1 (N : ℕ) (β : ℝ) (ρ : V → Measure ℝ) (t : V × V → ℝ)
    (U : State V M → ℝ) : ℝ :=
  ∫ x, Gram.damp (bath β ρ) signal (single N β t U) x ∂paths V M (rate M β t)

def Z2 (N P : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) (t : V × V → ℝ)
    (U : State V M → ℝ) : ℝ :=
  form (paths V M (rate M β t)) (influence false β u ρ) (single N β t U) (single P β t U)

omit [MeasurableSpace V] in
theorem single_nn (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {t : V × V → ℝ} (ht : ∀ e, 0 ≤ t e)
    (U : State V M → ℝ) (x : Line V M) : 0 ≤ single N β t U x := by
  unfold single
  split
  · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ =>
      div_nonneg (mul_nonneg (mul_nonneg hβ (ht _)) (boson_nonneg ..)) (rate_pos ..).le)
  · exact le_rfl

variable [MeasurableSingletonClass V]

omit [Fintype V] [MeasurableSingletonClass V] in
theorem overlap_nonneg (x y : Line V M) : 0 ≤ overlap x y :=
  integral_nonneg fun _ => mul_nonneg (occ_nonneg ..) (occ_nonneg ..)

theorem overlap_le {x y : Line V M} (hx : legal x) :
    overlap x y ≤ (number x : ℝ) * M := by
  rw [overlap, integral_prod_symm _ (((densityBM x).mul (densityBM y)).int _)]
  apply le_trans (b := ∫ _ : ℝ, (number x : ℝ) * M ∂unitTime)
  · refine integral_mono (((densityBM x).mul (densityBM y)).flip.avg Measure.count |>.int _)
      (integrable_const _) fun s => ?_
    rw [integral_count, ← particle_count hx s, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (occ_le ..) (occ_nonneg ..)
  · simp

variable (β : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]

theorem cov_le (hβ : 0 ≤ β) {u : ℝ} (hu : ∀ j, 2 * (ρ j).real univ ≤ u)
    (x y : Line V M) :
    2 * Gram.cov (bath β ρ) signal (x,y) ≤ β * u * overlap x y := by
  have hs := signalBM (V := V) (M := M)
  have hf := (hs.sect x).mul (hs.sect y)
  have hd := (densityBM x).mul (densityBM y)
  rw [Gram.cov, bathIntegral β ρ hf hβ, overlap, integral_prod _ (hd.int _),integral_count]
  rw [← mul_assoc, show 2 * (β/2) = β by ring, mul_assoc β u]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := hd.sect j
  let f := fun s => occ x j s * occ y j s
  have h1 : BM f := h
  have ha := h1.comp (measurable_fst (β := ℝ))
  have hb := h1.comp (measurable_snd (α := ℝ))
  have hc : BM (fun q : ℝ × ℝ => signal (x,(j,q)) * signal (y,(j,q))) :=
    hf.comp measurable_prodMk_left
  apply le_trans (b := ∫ q, f q.1 + f q.2 ∂mix β (ρ j))
  · refine integral_mono_ae (hc.int _) ((ha.add hb).int _) ?_
    filter_upwards [ae_pair β (ρ j)] with q hq
    simp only [signal, ite_eq_left hq.1.le, f]
    nlinarith [mul_nonneg (occ_nonneg x j q.1) (occ_nonneg y j q.2),
      mul_nonneg (occ_nonneg x j q.2) (occ_nonneg y j q.1)]
  · rw [integral_add (ha.int _) (hb.int _),
      ← integral_map_of_stronglyMeasurable measurable_fst h1.meas.stronglyMeasurable,
      ← integral_map_of_stronglyMeasurable measurable_snd h1.meas.stronglyMeasurable,
      Bath.fst, Bath.snd, integral_smul_measure, smul_eq_mul, ← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu j)
      (integral_nonneg fun _ => mul_nonneg (occ_nonneg ..) (occ_nonneg ..))

theorem independent_bound (hβ : 0 ≤ β) {u : ℝ} (hu : ∀ j, 2 * (ρ j).real univ ≤ u)
    (x y : Line V M) :
    influence false β u ρ (x,y) ≤ Real.exp (-Gram.cov (bath β ρ) signal (x,x)) *
      Real.exp (-Gram.cov (bath β ρ) signal (y,y)) := by
  have h := cov_le β ρ hβ hu x y
  have he : influence false β u ρ (x,y) =
      Real.exp (-(β*u) * overlap x y) * gauss (bath β ρ) signal (x,y) := by
    simp [influence,gauss,← Real.exp_add,sub_eq_add_neg]
  rw [he, Gram.gauss_factor signalBM]
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith

variable (t : V × V → ℝ) (U : State V M → ℝ)

theorem bare_nonbinding (N P : ℕ) (hβ : 0 ≤ β) {u : ℝ}
    (hu : ∀ j, 2 * (ρ j).real univ ≤ u) (ht : ∀ e, 0 ≤ t e) :
    Z2 N P β u ρ t U ≤ Z1 N β ρ t U * Z1 P β ρ t U := by
  have hn := singleBM N β t U
  have hp := singleBM P β t U
  have a := Gram.dampBM (bath β ρ) signalBM hn
  have b := Gram.dampBM (bath β ρ) signalBM hp
  rw [Z2, form, Z1, Z1, ← integral_prod_mul]
  refine integral_mono ((hn.formTerm hp (influenceBM ..)).int _)
    (((a.comp measurable_fst).mul (b.comp measurable_snd)).int _) fun p => ?_
  have h := mul_le_mul_of_nonneg_left (independent_bound β ρ hβ hu p.1 p.2)
    (mul_nonneg (single_nn N hβ ht U p.1) (single_nn P hβ ht U p.2))
  exact h.trans_eq (by unfold Gram.damp; ring)

theorem trace_gram (N : ℕ) :
    (Z1 N β ρ t U)^2 ≤ Z2 N N β 0 ρ t U := by
  have h := Gram.expansion (ν := bath β ρ) (μ := paths V M (rate M β t))
    signalBM (singleBM N β t U)
  have he : influence (M := M) false β 0 ρ = gauss (bath β ρ) signal := by
    funext p
    simp [influence,gauss,sub_eq_add_neg]
  rw [Z2, he, ← h.tsum_eq]
  have h0 := h.summable.le_tsum 0 fun n _ => mul_nonneg (by positivity)
    (Gram.moment_nonneg signalBM (Gram.dampBM _ signalBM (singleBM ..)) n)
  simpa only [pow_zero, Nat.factorial_zero,Nat.cast_one, div_one,one_mul,Gram.moment_zero,Z1]
    using h0

end Ohmic
