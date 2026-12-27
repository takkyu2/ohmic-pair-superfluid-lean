module

public import Ohmic.Gaussian

/-!
# Recognition of a signed path weight by discrete observations

A finite observation table can be post-processed by *any* real-valued rule. Its size
need not be bounded along the approximating sequence. This is important for currents
on continuous-time paths with no bound on the number of hops.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

def phase (x : ℝ) := x / |x|

theorem abs_phase_le (x : ℝ) : |phase x| ≤ 1 := by
  unfold phase
  rw [abs_div, abs_abs]
  by_cases hx : x = 0
  · simp [hx]
  rw [div_self (abs_ne_zero.mpr hx)]

theorem phase_mul (x y : ℝ) : phase (x * y) = phase x * phase y := by
  simp only [phase, abs_mul, mul_div_mul_comm]

theorem phase_pos {x : ℝ} (hx : 0 < x) : phase x = 1 := by
  rw [phase, abs_of_pos hx, div_self hx.ne']

theorem mul_phase (x : ℝ) : x * phase x = |x| := by
  by_cases he : x = 0
  · simp [he]
  rw [phase, ← mul_div_assoc, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr he)]

namespace Gram

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]

/-- Multipliers preserving the radical of the Gaussian form. -/
def Detect (μ : Measure X) (ν : Measure I) (F : X × I → ℝ) (v : X → ℝ) : Prop :=
  ∀ ⦃f : X → ℝ⦄, Null μ ν F f → Null μ ν F (fun x => f x * v x)

variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure I} [IsFiniteMeasure ν]
    {F : X × I → ℝ} {f v w : X → ℝ}

namespace Detect

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem const (a : ℝ) : Detect μ ν F (fun _ => a) := by
  intro f hf
  simpa only [mul_comm a] using hf.smul a

theorem add (hv : Detect μ ν F v) (hw : Detect μ ν F w) (hF : BM F) :
    Detect μ ν F (fun x => v x + w x) := by
  intro f hf
  simpa only [mul_add] using (hv hf).add (hw hf) hF

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem mul (hv : Detect μ ν F v) (hw : Detect μ ν F w) :
    Detect μ ν F (fun x => v x * w x) := by
  intro f hf
  simpa only [mul_assoc] using hw (hv hf)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem prod {ι : Type*} (s : Finset ι) {u : ι → X → ℝ}
    (hu : ∀ i ∈ s, Detect μ ν F (u i)) :
    Detect μ ν F (fun x => ∏ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (μ := μ) (ν := ν) (F := F) 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hu a (by simp)).mul (ih fun i hi => hu i (by simp [hi]))

theorem sum {ι : Type*} (s : Finset ι) {u : ι → X → ℝ}
    (hu : ∀ i ∈ s, Detect μ ν F (u i)) (hF : BM F) :
    Detect μ ν F (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (μ := μ) (ν := ν) (F := F) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (by simp)).add (ih fun i hi => hu i (by simp [hi])) hF

/-- Lagrange interpolation on the range, including the case of an absent label. -/
theorem atom (hv : Detect μ ν F v) (hF : BM F) (hs : (range v).Finite) (a : ℝ) :
    Detect μ ν F (fun x => if v x = a then (1 : ℝ) else 0) := by
  let s := hs.toFinset.erase a
  have eq : (fun x => if v x = a then (1 : ℝ) else 0) =
      fun x => ∏ z ∈ s, ((v x + -z) * (a-z)⁻¹) := by
    funext x
    split
    · rename_i h
      symm
      apply Finset.prod_eq_one
      intro z hz
      have hn := (Finset.mem_erase.mp hz).1
      rw [h, ← sub_eq_add_neg, mul_inv_cancel₀ (sub_ne_zero.mpr hn.symm)]
    · rename_i h
      exact (Finset.prod_eq_zero (i := v x)
        (Finset.mem_erase.mpr ⟨h, hs.mem_toFinset.mpr (mem_range_self _)⟩)
        (by simp)).symm
  rw [eq]
  exact prod s (u := fun z x => (v x + -z) * (a-z)⁻¹)
    fun z _ => (hv.add (const _) hF).mul (const _)

theorem table {ι : Type*} [Fintype ι] {A : X → ι → ℝ} (hF : BM F)
    (hs : ∀ i, (range fun x => A x i).Finite)
    (ha : ∀ i, Detect μ ν F (fun x => A x i)) (read : (ι → ℝ) → ℝ) :
    Detect μ ν F (fun x => read (A x)) := by
  have hr : (range A).Finite := (Set.Finite.pi' hs).subset (by
    rintro _ ⟨x,rfl⟩ i
    exact ⟨x,rfl⟩)
  let s := hr.toFinset
  have eq : (fun x => read (A x)) =
      fun x => ∑ a ∈ s, (∏ i, if A x i = a i then (1 : ℝ) else 0) * read a := by
    funext x
    simp only [Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
      forall_const, ← funext_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    exact (ite_eq_left (hr.mem_toFinset.mpr (mem_range_self _))).symm
  rw [eq]
  refine sum s (u := fun a x => (∏ i, if A x i = a i then (1 : ℝ) else 0) * read a)
    (fun a _ => ?_) hF
  exact (prod Finset.univ (u := fun i x => if A x i = a i then (1 : ℝ) else 0)
    fun i _ => (ha i).atom hF (hs i) (a i)).mul (const _)

end Detect

/-- A vector with nonzero total variation that can eventually be signed by
finite measurement rules has strictly positive quadratic form. -/
theorem strict {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (hF : BM F) (hf : BM f)
    (hpos : 0 < μ (Function.support f))
    (A : ∀ n, X → ι n → ℝ) (read : ∀ n, (ι n → ℝ) → ℝ)
    (hs : ∀ n i, (range fun x => A n x i).Finite)
    (ha : ∀ n i, Detect μ ν F (fun x => A n x i))
    (hr : ∀ x, f x ≠ 0 → ∀ᶠ n in atTop, phase (read n (A n x)) = phase (f x)) :
    0 < form μ (gauss ν F) f f := by
  refine (psd hF hf).lt_of_ne ?_
  intro e
  have he : Null μ ν F f := ⟨hf, e.symm⟩
  obtain ⟨B, -, hB⟩ := hf.bound
  have h : Null μ ν F (fun x => |f x|) := by
    refine Null.limit (v := fun n x => f x * phase (read n (A n x)))
      (fun n => Detect.table (A := A n) hF (hs n) (ha n)
        (fun a => phase (read n a)) he) hF (B := B) ?_ hf.abs ?_
    · intro n x
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_phase_le _)).trans (hB x)
    · intro x
      by_cases hx : f x = 0
      · simp [hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [hr x hx] with n hn
      rw [hn, mul_phase]
  have hp : 0 < ∫ x, damp ν F (fun y => |f y|) x ∂μ := by
    refine (integral_pos_iff_support_of_nonneg
      (fun x => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
      ((dampBM ν hF hf.abs).int μ)).mpr ?_
    exact hpos.trans_le (measure_mono fun x hx =>
      mul_ne_zero (abs_ne_zero.mpr hx) (Real.exp_pos _).ne')
  exact hp.ne' (h.mean hF)

end Gram
end Ohmic
