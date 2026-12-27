module

public import Ohmic.Quantize

/-! Uniform time tags on each product of unit time intervals. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory

variable {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p : X → I}

theorem integral_uniform (hp : Measurable p) (h : ∀ i, (μ (p ⁻¹' {i})).toReal = (Fintype.card I : ℝ)⁻¹)
    (f : I → ℝ) : ∫ t, f (p t) ∂μ = mean f := by
  let q i := (p ⁻¹' ({i} : Set I)).indicator (fun _ => f i)
  have hi i : MeasurableSet (p ⁻¹' ({i} : Set I)) := hp (measurableSet_singleton _)
  have he t : f (p t) = ∑ i, q i t := by
    simp [q,Set.indicator]
  have hm i : ∫ t, q i t ∂μ = (Fintype.card I : ℝ)⁻¹ * f i := by
    simp only [q,integral_indicator (hi _),setIntegral_const,Measure.real,h,smul_eq_mul]
  have hq (i) : Integrable (q i) μ := (integrable_const _).indicator (hi i)
  simp only [he]
  rw [integral_finsetSum univ (fun i _ => hq i)]
  simp only [hm,mean,Finset.mul_sum]

variable {B n k : ℕ} [NeZero B] [NeZero n]

def cubeTime (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => unitTime

instance cube_prob (k : ℕ) : IsProbabilityMeasure (cubeTime k) := by
  unfold cubeTime
  infer_instance

def tags (B n : ℕ) [NeZero B] [NeZero n] (u : Fin k → ℝ) := tag B n ∘ u

theorem tags_meas (B n k : ℕ) [NeZero B] [NeZero n] :
    Measurable (tags B n (k:=k)) :=
  Measurable.of_eval fun i => (tag_meas B n).comp (measurable_pi_apply i)

theorem tag_real (a : Stamp B n) :
    (unitTime (tag B n ⁻¹' {a})).toReal = (Fintype.card (Stamp B n):ℝ)⁻¹ := by
  simp only [tag_mass,ENNReal.toReal_ofReal (by positivity : 0 ≤ (↑(B*n):ℝ)⁻¹),Fintype.card_prod,Fintype.card_fin]

theorem tags_mass (a : Fin k → Stamp B n) :
    (cubeTime k (tags B n ⁻¹' {a})).toReal =
      (Fintype.card (Fin k → Stamp B n):ℝ)⁻¹ := by
  have he : tags B n ⁻¹' {a} = Set.univ.pi (fun i => tag B n ⁻¹' {a i}) := by
    ext t
    simp [tags,Set.mem_pi,funext_iff]
  rw [he,cubeTime,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [tag_real,Fintype.card_fun,prod_const,card_univ,Nat.cast_pow,inv_pow]

theorem tag_integral (f : Stamp B n → ℝ) :
    ∫ t, f (tag B n t) ∂unitTime = mean f :=
  integral_uniform (tag_meas _ _) tag_real _

theorem tags_integral (f : (Fin k → Stamp B n) → ℝ) :
    ∫ t, f (tags B n t) ∂cubeTime k = mean f :=
  integral_uniform (tags_meas _ _ _) tags_mass _

end Clock.Dyson

end Phase
end Ohmic
