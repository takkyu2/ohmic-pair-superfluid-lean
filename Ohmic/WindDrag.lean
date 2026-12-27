module

public import Ohmic.WindMixed
public import Ohmic.Reach
public import Ohmic.Common

/-! The mixed log derivative in the microscopic two-component path measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem finite (d : Bool) : FiniteMoments (Mwind d N β u ρ t U a) :=
  moments N β u ρ t U a d

theorem cross_eq (d : Bool) :
    crossMoment (Mwind d N β u ρ t U a) = response d N β u ρ t U a Int.cast Int.cast := by
  have hm : BM (fun x => (winding a x:ℝ)*single N β t U x) := by
    simpa using momentBM N β t U a 1 (by decide)
  exact (split N β u ρ t U a d Int.cast Int.cast hm hm).tsum_eq

theorem total :
    Z (Mwind false N β u ρ t U a) 0 0 = Z2 N N β u ρ t U := by
  have hh := split N β u ρ t U a false (fun _ => 1) (fun _ => 1)
    (by simpa using singleBM N β t U) (by simpa using singleBM N β t U)
  simpa [response,Z,phase,Z2] using hh.tsum_eq

theorem rest (m : State V M) (hm : ∑ j, (m j).val = N) :
    reachable N β t U a 0 := by
  apply ordered_positive (rate_pos ..) (n := 0) (m,Fin.elim0)
  intro τ _ _
  let x : Line V M := place 0 ((m,Fin.elim0),τ)
  have h : legal x := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => ?_, fun i => Fin.elim0 i⟩
    change ((m j).val : ℤ) + (∑ i : Fin 0, _) = _
    simp [x,place]
  change sector N β t U a 0 x ≠ 0
  have h0 : number x = N := hm
  have h1 : winding a x = 0 := Finset.sum_eq_zero fun i => Fin.elim0 i
  rw [sector,ite_eq_left h1,single,ite_eq_left (And.intro h h0)]
  exact mul_ne_zero (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun i => Fin.elim0 i)

theorem active_pos (hβ : 0 < β) (hu : u ≤ 0) (hρ : ∀ j, 0 < ρ j univ)
    (m : State V M) (hm : ∑ j, (m j).val = N) (θ : ℝ) :
    0 < Z (Mwind false N β u ρ t U a) θ (-θ) := by
  rw [same_axis]
  exact add_pos_of_pos_of_nonneg
    (response_strict N β u ρ t U a hβ hu hρ (C θ) (cb ..) 0
      (rest N β t U a m hm) (by simp [C]))
    (response_psd N β u ρ t U a hβ.le hu _ (sb ..))

theorem drag_eq (d : Bool) (ℓ volume : ℝ) (hz : 0 < Z (Mwind d N β u ρ t U a) 0 0) :
    drag (Mwind d N β u ρ t U a) β ℓ volume =
    (ℓ^2/(β*volume)) * (response d N β u ρ t U a Int.cast Int.cast /
      Z (Mwind d N β u ρ t U a) 0 0) := by
  rw [(finite N β u ρ t U a d).normalized hz,cross_eq]

theorem contact_limit (hβ : 0 ≤ β) {f g : Line V M → ℝ} (hf : BM f) (hg : BM g)
    (μ : Measure (Line V M)) [IsFiniteMeasure μ] :
    Tendsto (fun v => form μ (influence false β v ρ) f g) (𝓝[>] (0:ℝ))
      (𝓝 (form μ (influence false β 0 ρ) f g)) := by
  let B := fun p : Line V M × Line V M => |f p.1 * g p.2|
  have hb : BM B := ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).abs
  unfold form
  refine tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun v => (hf.formTerm hg (influenceBM β v ρ false)).meas.aestronglyMeasurable)
    ?_ (hb.int _) (.of_forall fun p => ?_)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    refine .of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [influence,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hβ (mem_Ioi.mp hv).le)) (overlap_nonneg ..)).trans
      (integral_nonneg fun _ => sq_nonneg _))
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have h : Continuous (fun v => f p.1*g p.2*influence false β v ρ p) := by
    unfold influence
    fun_prop
  exact h.continuousAt

end Ohmic.Fourier
