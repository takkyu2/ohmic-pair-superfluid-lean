module

public import Ohmic.Bounded
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Integral Gaussian Gram forms

The index measure need not be atomic. The proof keeps the full signed path density.
The zero case of the Taylor expansion allows multiplication by individual observations.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]

def gauss (ν : Measure I) (F : X × I → ℝ) (p : X × X) : ℝ :=
  Real.exp (-(∫ i, (F (p.1, i) - F (p.2, i))^2 ∂ν))

namespace Gram

def cov (ν : Measure I) (F : X × I → ℝ) (p : X × X) : ℝ :=
  ∫ i, F (p.1, i) * F (p.2, i) ∂ν

def power (ν : Measure I) (F : X × I → ℝ) (n : ℕ) (p : X × X) : ℝ :=
  (cov ν F p)^n

variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure I} [IsFiniteMeasure ν]
    {F : X × I → ℝ} {f g : X → ℝ}

theorem covBM (ν : Measure I) [IsFiniteMeasure ν] (hF : BM F) : BM (cov ν F) :=
  BM.avg (u := fun p : (X × X) × I => F (p.1.1,p.2) * F (p.1.2,p.2))
    ((hF.comp (by fun_prop)).mul (hF.comp (by fun_prop))) ν

theorem powerBM (ν : Measure I) [IsFiniteMeasure ν] (hF : BM F) (n : ℕ) :
    BM (power ν F n) := (covBM ν hF).pow n

theorem gaussBM (ν : Measure I) [IsFiniteMeasure ν] (hF : BM F) : BM (gauss ν F) :=
  (BM.avg (u := fun p : (X × X) × I => (F (p.1.1,p.2) - F (p.1.2,p.2))^2)
    (((hF.comp (by fun_prop)).sub (hF.comp (by fun_prop))).pow 2) ν).neg.exp

omit [IsFiniteMeasure ν] [MeasurableSpace X] in
theorem gauss_symm (x y : X) : gauss ν F (x,y) = gauss ν F (y,x) := by
  unfold gauss
  congr 2
  apply integral_congr_ae
  filter_upwards with i
  ring

omit [IsFiniteMeasure ν] [MeasurableSpace X] in
theorem gauss_pos (p : X × X) : 0 < gauss ν F p := Real.exp_pos _

omit [IsFiniteMeasure ν] [MeasurableSpace X] in
theorem gauss_le_one (p : X × X) : gauss ν F p ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))

theorem gauss_factor (hF : BM F) (p : X × X) :
    gauss ν F p = Real.exp (-(cov ν F (p.1,p.1))) *
      Real.exp (-(cov ν F (p.2,p.2))) * Real.exp (2 * cov ν F p) := by
  unfold gauss cov
  simp only [← Real.exp_add]
  congr 1
  rw [← integral_const_mul, ← integral_neg, ← integral_neg, ← integral_neg]
  have hx := hF.sect p.1
  have hy := hF.sect p.2
  rw [← integral_add ((hx.mul hx).neg.int ν) ((hy.mul hy).neg.int ν),
      ← integral_add (((hx.mul hx).neg.add (hy.mul hy).neg).int ν)
        (((BM.const 2).mul (hx.mul hy)).int ν)]
  apply integral_congr_ae
  filter_upwards with i
  ring

omit [IsFiniteMeasure ν] in
theorem moment_zero :
    form μ (power ν F 0) f f = (∫ x, f x ∂μ)^2 := by
  simp only [form, power, pow_zero, mul_one, integral_prod_mul, sq]

def observe (F : X × I → ℝ) (f : X → ℝ) (i : I) (x : X) := f x * F (x,i)

theorem obsBM (hF : BM F) (hf : BM f) (i : I) : BM (observe F f i) :=
  hf.mul (hF.flip.sect i)

theorem joint (hF : BM F) (hf : BM f) (ν : Measure I) [IsFiniteMeasure ν] (n : ℕ) :
    BM (fun q : I × (X × X) =>
      observe F f q.1 q.2.1 * observe F f q.1 q.2.2 * power ν F n q.2) := by
  unfold observe
  exact (((hf.comp (by fun_prop)).mul (hF.comp (by fun_prop))).mul
    ((hf.comp (by fun_prop)).mul (hF.comp (by fun_prop)))).mul
      ((powerBM ν hF n).comp measurable_snd)

theorem moment_step (hF : BM F) (hf : BM f) (n : ℕ) :
    form μ (power ν F (n+1)) f f =
      ∫ i, form μ (power ν F n) (observe F f i) (observe F f i) ∂ν := by
  unfold form
  rw [integral_integral_swap (f := fun i (p : X × X) =>
    observe F f i p.1 * observe F f i p.2 * power ν F n p) ((joint hF hf ν n).int _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [power, pow_succ, cov]
  rw [← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with i
  unfold observe
  ring

theorem moment_nonneg (hF : BM F) (hf : BM f) (n : ℕ) :
    0 ≤ form μ (power ν F n) f f := by
  induction n generalizing f with
  | zero => rw [moment_zero]; exact sq_nonneg _
  | succ n ih =>
    rw [moment_step hF hf]
    exact integral_nonneg fun i => ih (obsBM hF hf i)

theorem exp_sum {K : X × X → ℝ} (hK : BM K) (hf : BM f) :
    HasSum (fun n : ℕ => (2^n / n.factorial : ℝ) * form μ (fun p => (K p)^n) f f)
      (form μ (fun p => Real.exp (2 * K p)) f f) := by
  obtain ⟨a, ha, h⟩ := hK.bound
  obtain ⟨b, hb, h'⟩ := hf.bound
  unfold form
  simp only [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun n (_ : X × X) => ((2*a)^n / n.factorial) * (b*b))
    (fun n => ((BM.const _).mul (hf.formTerm hf (hK.pow n))).meas.aestronglyMeasurable)
    (fun n => .of_forall fun p => ?_)
    (.of_forall fun _ => (Real.summable_pow_div_factorial (2*a)).mul_right _)
    (integrable_const _) (.of_forall fun p => ?_)
  · simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      Nat.abs_cast]
    calc
      _ ≤ (2^n / n.factorial : ℝ) * (b * b * a^n) := by
        gcongr
        · exact h' _
        · exact h' _
        · exact h _
      _ = _ := by rw [mul_pow]; ring
  · have hs := (NormedSpace.expSeries_div_hasSum_exp (2 * K p)).mul_left (f p.1 * f p.2)
    rw [← Real.exp_eq_exp_ℝ] at hs
    convert hs using 1
    funext n
    rw [mul_pow]
    ring

def damp (ν : Measure I) (F : X × I → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  f x * Real.exp (-(cov ν F (x,x)))

theorem dampBM (ν : Measure I) [IsFiniteMeasure ν] (hF : BM F) (hf : BM f) :
    BM (damp ν F f) :=
  hf.mul ((covBM ν hF).comp (by fun_prop)).neg.exp

theorem expansion (hF : BM F) (hf : BM f) :
    HasSum (fun n : ℕ => (2^n / n.factorial : ℝ) *
      form μ (power ν F n) (damp ν F f) (damp ν F f)) (form μ (gauss ν F) f f) := by
  convert exp_sum (μ := μ) (covBM ν hF) (dampBM ν hF hf) using 1
  · rfl
  unfold form
  apply integral_congr_ae
  filter_upwards with p
  rw [gauss_factor hF]
  unfold damp
  ring

theorem psd (hF : BM F) (hf : BM f) : 0 ≤ form μ (gauss ν F) f f :=
  HasSum.nonneg (fun n => mul_nonneg (by positivity)
    (moment_nonneg hF (dampBM ν hF hf) n)) (expansion hF hf)


theorem CS (hF : BM F) (hf : BM f) (hg : BM g) :
    form μ (gauss ν F) f g ^ 2 ≤
      form μ (gauss ν F) f f * form μ (gauss ν F) g g := by
  have hK := gaussBM ν hF
  have e : ∀ t : ℝ, 0 ≤ form μ (gauss ν F) f f * t^2 +
       2 * form μ (gauss ν F) f g * t + form μ (gauss ν F) g g := by
    intro t
    have htf := (BM.const t).mul hf
    have h := psd (μ := μ) (ν := ν) hF (htf.add hg)
    rw [form_add_left hK htf hg (htf.add hg), form_add_right hK htf htf hg,
      form_add_right hK hg htf hg, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, form_swap gauss_symm (f := g) (g := f)] at h
    linarith
  simp only [sq] at e
  have := discrim_le_zero e
  unfold discrim at this
  linarith

def Null (μ : Measure X) (ν : Measure I) (F : X × I → ℝ) (f : X → ℝ) : Prop :=
  BM f ∧ form μ (gauss ν F) f f = 0

namespace Null

theorem moments (he : Null μ ν F f) (hF : BM F) (n : ℕ) :
    form μ (power ν F n) (damp ν F f) (damp ν F f) = 0 := by
  have hs := expansion (μ := μ) (ν := ν) hF he.1
  have hn := hs.summable.le_tsum n (fun i _ => mul_nonneg (by positivity)
    (moment_nonneg hF (dampBM ν hF he.1) i))
  rw [hs.tsum_eq, he.2] at hn
  exact le_antisymm (nonpos_of_mul_nonpos_right hn (by positivity))
    (moment_nonneg hF (dampBM ν hF he.1) n)

theorem mean (he : Null μ ν F f) (hF : BM F) :
    ∫ x, damp ν F f x ∂μ = 0 := by
  have h := he.moments hF 0
  rw [moment_zero] at h
  exact sq_eq_zero_iff.mp h

theorem obs_of_succ (hf : BM f) (hF : BM F)
    (hs : ∀ n : ℕ, form μ (power ν F (n+1)) (damp ν F f) (damp ν F f) = 0) :
    ∀ᵐ i ∂ν, Null μ ν F (observe F f i) := by
  have hd := dampBM ν hF hf
  have h : ∀ᵐ i ∂ν, ∀ n : ℕ,
      form μ (power ν F n) (observe F (damp ν F f) i) (observe F (damp ν F f) i) = 0 := by
    rw [ae_all_iff]
    intro n
    have e := hs n
    rw [moment_step hF hd] at e
    exact (integral_eq_zero_iff_of_nonneg
      (fun i => moment_nonneg hF (obsBM hF hd i) n)
      (((joint hF hd ν n).avg (μ.prod μ)).int ν)).mp e
  filter_upwards [h] with i hi
  refine ⟨obsBM hF hf i, ?_⟩
  have e := expansion (μ := μ) (ν := ν) hF (obsBM hF hf i)
  have d : damp ν F (observe F f i) = observe F (damp ν F f) i := by
    funext x
    unfold damp observe
    ring
  simp only [d, hi, mul_zero] at e
  exact e.unique hasSum_zero

theorem obs (he : Null μ ν F f) (hF : BM F) :
    ∀ᵐ i ∂ν, Null μ ν F (observe F f i) :=
  obs_of_succ he.1 hF (fun n => he.moments hF (n+1))

theorem orthogonal (he : Null μ ν F f) (hF : BM F) (hg : BM g) :
    form μ (gauss ν F) f g = 0 := by
  have h := CS (μ := μ) (ν := ν) hF he.1 hg
  rw [he.2, zero_mul] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem smul (he : Null μ ν F f) (a : ℝ) : Null μ ν F (fun x => a * f x) := by
  refine ⟨(BM.const _).mul he.1, ?_⟩
  rw [form_smul_left, form_smul_right, he.2, mul_zero, mul_zero]

theorem add (he : Null μ ν F f) (he' : Null μ ν F g) (hF : BM F) :
    Null μ ν F (fun x => f x + g x) := by
  have h := he.1.add he'.1
  refine ⟨h, ?_⟩
  rw [form_add_left (gaussBM ν hF) he.1 he'.1 h,
    he.orthogonal hF h, he'.orthogonal hF h, add_zero]

/-- Null vectors are closed under bounded pointwise limits. -/
theorem limit {v : ℕ → X → ℝ} {B : ℝ} (hv : ∀ n, Null μ ν F (v n)) (hF : BM F)
    (hb : ∀ n x, |v n x| ≤ B) (hf : BM f)
    (hl : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) : Null μ ν F f := by
  refine ⟨hf, ?_⟩
  have H : Tendsto (fun n => form μ (gauss ν F) (v n) (v n)) atTop
      (𝓝 (form μ (gauss ν F) f f)) := by
    unfold form
    refine tendsto_integral_of_dominated_convergence (fun _ => B*B)
      (fun n => ((hv n).1.formTerm (hv n).1 (gaussBM ν hF)).meas.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos _)]
      exact (mul_le_of_le_one_right (by positivity) (gauss_le_one _)).trans
        (mul_le_mul (hb n p.1) (hb n p.2) (abs_nonneg _) ((abs_nonneg _).trans (hb n p.1)))
    · exact ((hl p.1).mul (hl p.2)).mul tendsto_const_nhds
  simp only [fun n => (hv n).2] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

end Null

end Gram
end Ohmic
