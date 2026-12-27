module

public import Ohmic.Sampling

/-! Transfer bounded one- and two-time clock averages to Lebesgue integrals. -/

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

variable {B : ℕ} [NeZero B]

theorem mean_integral (B n : ℕ) [NeZero B] (f : Time B (n+1) → ℝ) :
    mean f = ∫ t, f (observer B n t) ∂unitTime :=
  (tag_integral (B:=B) (n:=n+2) f).symm

theorem observer_meas (B n : ℕ) [NeZero B] (f : Time B (n+1) → ℝ) :
    Measurable (fun t => f (observer B n t)) :=
  (measurable_of_countable f).comp (tag_meas B (n+2))

theorem avg_converges {f : ℝ → ℝ} {a : ∀ n, Time B (n+1) → ℝ} {R : ℝ}
    (h : ∀ n i, |a n i| ≤ R)
    (hl : ∀ᵐ t ∂unitTime, Tendsto (fun n => a n (observer B n t)) atTop (𝓝 (f t))) :
    Tendsto (fun n => mean (a n)) atTop (𝓝 (∫ t, f t ∂unitTime)) := by
  simp only [mean_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => R)
    (fun n => (observer_meas B n _).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun i => ?_) hl
  exact (Real.norm_eq_abs _).trans_le (h _ _)

theorem avg2_converges {f : ℝ → ℝ → ℝ} {a : ∀ n, Time B (n+1) → Time B (n+1) → ℝ}
    {R : ℝ} (h : ∀ n i j, |a n i j| ≤ R)
    (hl : ∀ᵐ t ∂unitTime, ∀ᵐ s ∂unitTime, Tendsto
      (fun n => a n (observer B n t) (observer B n s)) atTop (𝓝 (f t s))) :
    Tendsto (fun n => mean fun i => mean (a n i)) atTop
      (𝓝 (∫ t, ∫ s, f t s ∂unitTime ∂unitTime)) := by
  refine avg_converges (R:=R) (B:=B) (a:=fun n i => mean (a n i)) (fun n i => ?_) ?_
  · exact abs_le.mpr ⟨mean_lower fun j => (abs_le.mp (h n i j)).1,
      avg_upper fun j => (abs_le.mp (h n i j)).2⟩
  filter_upwards [hl] with t ht
  exact avg_converges (R:=R) (B:=B) (a:=fun n => a n (observer B n t)) (fun n j => h n _ j) ht

end Clock.Dyson

end Phase
end Ohmic
