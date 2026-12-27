module

public import Ohmic.Common

/-! Absolute convergence of the signed winding expansion through two powers in each variable. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem observable_sum {X I : Type} [MeasurableSpace X] {μ : Measure X} [Countable I]
    [DecidableEq I] {label : X → I} (hl : ∀ i, MeasurableSet {x | label x = i})
    {f : X → ℝ} (hf : Integrable f μ) :
    HasSum (fun i => ∫ x, if label x = i then f x else 0 ∂μ) (∫ x, f x ∂μ) := by
  let B := fun i x => if label x = i then ‖f x‖ else 0
  have hb (x) : HasSum (fun i => B i x) ‖f x‖ := hasSum_ite_eq' _ _
  refine hasSum_integral_of_dominated_convergence B
    (fun i => (hf.indicator (hl i)).aestronglyMeasurable.congr
      (.of_forall fun x => by simp [Set.indicator])) ?_
    (.of_forall fun x => (hb x).summable) ?_ (.of_forall fun x => hasSum_ite_eq' _ _)
  · exact fun i => .of_forall fun x => by unfold B; split <;> simp
  simp_rw [fun x => (hb x).tsum_eq]
  exact hf.norm

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem wind_meas : Measurable (fun x : Line V M => winding a x) :=
  (measurable_of_countable (fun y : Word V M => ∑ i, a (y.edge i))).comp measurable_fst

theorem split (common : Bool) (b c : ℤ → ℝ)
    (hb : BM (fun x => b (winding a x) * single N β t U x))
    (hc : BM (fun x => c (winding a x) * single N β t U x)) :
    HasSum (fun w : ℤ × ℤ => b w.1 * c w.2 * Mwind common N β u ρ t U a w.1 w.2)
      (response common N β u ρ t U a b c) := by
  let μ := paths V M (rate M β t)
  let label := fun p : Line V M × Line V M => (winding a p.1,winding a p.2)
  have hm : Measurable label :=
    ((wind_meas a).comp measurable_fst).prodMk ((wind_meas a).comp measurable_snd)
  have hh := observable_sum (label := label)
    (fun w => measurableSet_eq_fun hm measurable_const)
    ((hb.formTerm hc (influenceBM β u ρ common)).int (μ.prod μ))
  convert hh using 1 <;> try rfl
  funext w
  rw [Mwind,form,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [sector,label,Prod.ext_iff]
  by_cases h₁ : winding a p.1 = w.1 <;> by_cases h₂ : winding a p.2 = w.2 <;>
    simp [h₁,h₂]
  ring

theorem moments (common : Bool) (j k : ℕ) (hj : j ≤ 2) (hk : k ≤ 2) :
    Summable (fun w : ℤ × ℤ =>
      |(w.1:ℝ)^j * (w.2:ℝ)^k * Mwind common N β u ρ t U a w.1 w.2|) :=
  (split N β u ρ t U a common (fun w => (w:ℝ)^j) (fun w => (w:ℝ)^k)
    (momentBM _ _ _ _ _ _ hj) (momentBM _ _ _ _ _ _ hk)).summable.abs

end Ohmic.Fourier
