module

public import Ohmic.ReverseLine

/-! The continuous oscillator mixture is invariant under simultaneous reflection of its two times. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Reverse

open Classical

variable {V : Type} {M : ℕ}

open Bath

theorem invariant {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → X}
    (hf : MeasurePreserving f μ μ) {g : X → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ x, g (f x) = g x) :
    MeasurePreserving f (μ.withDensity g) (μ.withDensity g) := by
  refine ⟨hf.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply hf.measurable hA,withDensity_apply _ (hf.measurable hA),
    withDensity_apply _ hA,← lintegral_indicator (hf.measurable hA),← lintegral_indicator hA]
  have hh : (f ⁻¹' A).indicator g = fun x => A.indicator g (f x) := by
    funext x
    simp [Set.indicator,h]
  rw [hh,← lintegral_map (hg.indicator hA) hf.measurable,hf.map_eq]

theorem mix_preserved (β : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    MeasurePreserving (mirror.prodCongr mirror) (mix β ρ) (mix β ρ) := by
  let f := mirror.prodCongr mirror
  have hp : MeasurePreserving f (unitTime.prod unitTime) (unitTime.prod unitTime) :=
    time_preserved.prod time_preserved
  have hh := (MeasurePreserving.id ρ).prod hp
  have hk (x : ℝ × ℝ × ℝ) :
      kernel (β*x.1) (1-x.2.1) (1-x.2.2) = kernel (β*x.1) x.2.1 x.2.2 := by
    rw [kernel,kernel,sub_sub_sub_cancel_left,abs_sub_comm]
  have hs := invariant hh (kernel_meas β).ennreal_ofReal
    (fun x => congrArg ENNReal.ofReal (hk x))
  refine ⟨hp.measurable,?_⟩
  rw [mix,Measure.map_map hp.measurable measurable_snd]
  have e := congrArg (fun μ : Measure (ℝ × ℝ × ℝ) => μ.map Prod.snd) hs.map_eq
  simp only [Measure.map_map measurable_snd hs.measurable] at e
  exact e

theorem mix_ae (β : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {P : ℝ → Prop} (hp : ∀ᵐ s ∂unitTime, P s) : ∀ᵐ q ∂mix β ρ, P q.1 ∧ P q.2 := by
  have h : ∀ᵐ s ∂(ρ univ • unitTime), P s := by
    rw [ae_iff,smul_apply,smul_eq_mul,ae_iff.mp hp,mul_zero]
  have h₁ : ∀ᵐ q ∂mix β ρ, P q.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [Bath.fst]; exact h
  have h₂ : ∀ᵐ q ∂mix β ρ, P q.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [Bath.snd]; exact h
  exact h₁.and h₂

theorem signal_ae (β : ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ] {x : Line V M}
    (hx : legal x) (j : V) : ∀ᵐ q ∂mix β ρ,
      signal (rev x,j,(mirror.prodCongr mirror) q) = signal (x,j,q) := by
  filter_upwards [mix_ae β ρ (state_ae hx),ae_pair β ρ] with q h hq
  change occ (rev x) j (1-q.1) - (if 0 ≤ 1-q.2 then occ (rev x) j (1-q.2) else 0) = _
  simp only [signal,le_of_lt hq.1,sub_nonneg.mpr hq.2.le,ite_true,occ,h.1,h.2]

end Ohmic.Reverse
