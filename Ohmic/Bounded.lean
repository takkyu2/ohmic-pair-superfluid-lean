module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
Bounded measurable real functions. All the integrations here are over finite positive
measures. In particular a negative bond weight is part of the integrand.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def BM (f : X → ℝ) : Prop := Measurable f ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |f x| ≤ c

namespace BM

variable {f g : X → ℝ}

theorem meas (hf : BM f) : Measurable f := hf.1

theorem bound (hf : BM f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |f x| ≤ c := hf.2

theorem int (hf : BM f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨c, -, h⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable c
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x)

theorem const (c : ℝ) : BM (fun _ : X => c) :=
  ⟨measurable_const, |c|, abs_nonneg _, fun _ => le_rfl⟩

theorem comp (hf : BM f) {a : Y → X} (ha : Measurable a) : BM (fun y => f (a y)) := by
  obtain ⟨c, hc, h⟩ := hf.2
  exact ⟨hf.1.comp ha, c, hc, fun _ => h _⟩

theorem add (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨c, hc, h⟩ := hf.2
  obtain ⟨d, hd, k⟩ := hg.2
  exact ⟨hf.1.add hg.1, c + d, add_nonneg hc hd,
    fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩

theorem neg (hf : BM f) : BM (fun x => -f x) := by
  obtain ⟨c, hc, h⟩ := hf.2
  exact ⟨hf.1.neg, c, hc, fun x => by simpa using h x⟩

theorem sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨c, hc, h⟩ := hf.2
  obtain ⟨d, hd, k⟩ := hg.2
  refine ⟨hf.1.mul hg.1, c * d, mul_nonneg hc hd, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) hc

theorem pow (hf : BM f) (n : ℕ) : BM (fun x => f x ^ n) := by
  obtain ⟨c, hc, h⟩ := hf.2
  refine ⟨hf.1.pow_const n, c^n, pow_nonneg hc _, fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _

theorem exp (hf : BM f) : BM (fun x => Real.exp (f x)) := by
  obtain ⟨c, -, h⟩ := hf.2
  exact ⟨hf.1.exp, Real.exp c, Real.exp_nonneg _, fun x => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h x))⟩

theorem abs (hf : BM f) : BM (fun x => |f x|) := by
  obtain ⟨c, hc, h⟩ := hf.2
  exact ⟨(continuous_abs.measurable.comp hf.1), c, hc, fun x => by simpa using h x⟩

theorem ite {p : X → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    (hf : BM f) (hg : BM g) : BM (fun x => if p x then f x else g x) := by
  obtain ⟨c, hc, h⟩ := hf.2
  obtain ⟨d, -, k⟩ := hg.2
  refine ⟨Measurable.ite hp hf.1 hg.1, max c d, le_max_of_le_left hc, fun x => ?_⟩
  dsimp only
  split
  · exact le_max_of_le_left (h x)
  · exact le_max_of_le_right (k x)

theorem sum {ι : Type*} (s : Finset ι) {u : ι → X → ℝ} (hu : ∀ i ∈ s, BM (u i)) :
    BM (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (by simp)).add (ih fun i hi => hu i (by simp [hi]))

theorem prod {ι : Type*} (s : Finset ι) {u : ι → X → ℝ} (hu : ∀ i ∈ s, BM (u i)) :
    BM (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hu a (by simp)).mul (ih fun i hi => hu i (by simp [hi]))

theorem avg {u : X × Y → ℝ} (hu : BM u) (ν : Measure Y) [IsFiniteMeasure ν] :
    BM (fun x => ∫ y, u (x, y) ∂ν) := by
  obtain ⟨c, hc, h⟩ := hu.2
  refine ⟨hu.1.stronglyMeasurable.integral_prod_right'.measurable, c * ν.real univ,
    mul_nonneg hc measureReal_nonneg, fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (.of_forall fun y => by
    simpa only [Real.norm_eq_abs] using h (x,y))

theorem sect {u : X × Y → ℝ} (hu : BM u) (x : X) : BM (fun y => u (x, y)) :=
  hu.comp measurable_prodMk_left

theorem flip {u : X × Y → ℝ} (hu : BM u) : BM (fun p : Y × X => u (p.2, p.1)) :=
  hu.comp measurable_swap

end BM

/-- The signed bilinear form of two path weights. -/
def form (μ : Measure X) (K : X × X → ℝ) (f g : X → ℝ) : ℝ :=
  ∫ p, f p.1 * g p.2 * K p ∂μ.prod μ

variable {μ : Measure X} [IsFiniteMeasure μ] {K : X × X → ℝ} {f g h : X → ℝ}

theorem BM.formTerm (hf : BM f) (hg : BM g) (hK : BM K) :
    BM (fun p : X × X => f p.1 * g p.2 * K p) :=
  ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul hK

theorem form_swap (hsym : ∀ x y, K (x, y) = K (y, x)) :
    form μ K f g = form μ K g f := by
  unfold form
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  change f p.2 * g p.1 * K (p.2,p.1) = _
  rw [hsym, mul_comm (f _) (g _)]

theorem form_add_left (hK : BM K) (hf : BM f) (hg : BM g) (hh : BM h) :
    form μ K (fun x => f x + g x) h = form μ K f h + form μ K g h := by
  simp only [form, add_mul]
  exact integral_add ((hf.formTerm hh hK).int _) ((hg.formTerm hh hK).int _)

theorem form_add_right (hK : BM K) (hf : BM f) (hg : BM g) (hh : BM h) :
    form μ K f (fun x => g x + h x) = form μ K f g + form μ K f h := by
  simp only [form, mul_add, add_mul]
  exact integral_add ((hf.formTerm hg hK).int _) ((hf.formTerm hh hK).int _)

omit [IsFiniteMeasure μ] in
theorem form_smul_left (a : ℝ) :
    form μ K (fun x => a * f x) g = a * form μ K f g := by
  simp only [form, mul_assoc, integral_const_mul]

omit [IsFiniteMeasure μ] in
theorem form_smul_right (a : ℝ) :
    form μ K f (fun x => a * g x) = a * form μ K f g := by
  simp only [form, mul_left_comm (f _) a, mul_assoc, integral_const_mul]

theorem form_sum_left {ι : Type*} (s : Finset ι) {u : ι → X → ℝ}
    (hK : BM K) (hu : ∀ i ∈ s, BM (u i)) (hg : BM g) :
    form μ K (fun x => ∑ i ∈ s, u i x) g = ∑ i ∈ s, form μ K (u i) g := by
  simp only [form, Finset.sum_mul]
  exact integral_finsetSum s fun i hi => ((hu i hi).formTerm hg hK).int _

theorem form_sum_right {ι : Type*} (s : Finset ι) {u : ι → X → ℝ}
    (hK : BM K) (hf : BM f) (hu : ∀ i ∈ s, BM (u i)) :
    form μ K f (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, form μ K f (u i) := by
  simp only [form, Finset.mul_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i hi => (hf.formTerm (hu i hi) hK).int _

end Ohmic
