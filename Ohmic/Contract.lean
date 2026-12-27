module

public import Ohmic.Pairing

/-! Iterated Cauchy–Schwarz for edge clocks, with arbitrary fixed external records. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E V Ω : Type} [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype Ω] [Nonempty Ω]

def rootMean (s : Finset E) (f : (E → Ω) → ℝ) (x : E → Ω) :=
  Real.sqrt (smooth s (fun y => f y ^ 2) x)

omit [Nonempty Ω] in
theorem rootMean_nn (s : Finset E) (f : (E → Ω) → ℝ) (x : E → Ω) :
    0 ≤ rootMean s f x := Real.sqrt_nonneg _

omit [Nonempty Ω] in
theorem rootMean_sq (s : Finset E) (f : (E → Ω) → ℝ) (x : E → Ω) :
    rootMean s f x ^ 2 = smooth s (fun y => f y ^ 2) x :=
  Real.sq_sqrt (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))

omit [Nonempty Ω] in
theorem Uses.rootMean {s t : Finset E} {f : (E → Ω) → ℝ} (h : Uses s f) :
    Uses (s \ t) (Tensor.rootMean t f) := by
  have h' : Uses s (fun x => f x ^ 2) :=
    fun x y he => congrArg (fun a : ℝ => a ^ 2) (h x y he)
  exact fun x y he => congrArg Real.sqrt (h'.smooth x y he)

theorem rootMean_more (s t : Finset E) (f : (E → Ω) → ℝ) (x : E → Ω) :
    rms (fun y => rootMean s f (mix t x y)) = rootMean (s ∪ t) f x := by
  simp only [rms,rootMean_sq]
  exact congrArg Real.sqrt (congrFun (smooth_more s t (fun y => f y ^ 2)) x)

theorem smooth_none (f : (E → Ω) → ℝ) (x : E → Ω) : smooth ∅ f x = f x := by
  simp only [smooth,show ∀ y, mix ∅ x y = x by intro y; ext; simp [mix],mean_const]

omit [Nonempty Ω] in
theorem smooth_all (f : (E → Ω) → ℝ) (x : E → Ω) : smooth univ f x = mean f := by
  simp only [smooth,show ∀ y, mix univ x y = y by intro y; ext; simp [mix]]

/-- Each origin of randomness has at most two readers.  Resample an arbitrary
set of coordinates, keeping the other coordinates fixed. -/
theorem contract {H : E → Finset V} (hc : ∀ e, (H e).card ≤ 2)
    (u : Finset V) (f : V → (E → Ω) → ℝ) (hn : ∀ v ∈ u, ∀ x, 0 ≤ f v x)
    (hu : ∀ v, Uses (Thin.incident H v) (f v)) (s : Finset E) (x : E → Ω) :
    smooth s (fun y => ∏ i ∈ u, f i y) x ≤ ∏ i ∈ u, rootMean s (f i) x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [smooth_none]
    refine le_of_eq (prod_congr rfl fun i hi => ?_)
    rw [rootMean,smooth_none,Real.sqrt_sq (hn i hi x)]
  | @insert e s he ih =>
    rw [show insert e s = s ∪ {e} by ext; simp,← smooth_more]
    unfold smooth
    refine (mean_mono (fun y => ih (mix {e} x y))).trans ?_
    simp only [← rootMean_more]
    apply pairwise_bound u (H e) (hc e) (fun i y => rootMean s (f i) (mix {e} x y))
      (fun _ _ => rootMean_nn ..)
    intro i _ hi y z
    exact (hu i).rootMean _ _ fun k hk => by
      obtain ⟨hk',_⟩ := mem_sdiff.mp hk
      have h : k ≠ e := fun heq => hi (heq ▸ (mem_filter.mp hk').2)
      simp [mix,h]

theorem product_bound {H : E → Finset V} (hc : ∀ e, (H e).card ≤ 2)
    (u : Finset V) (f : V → (E → Ω) → ℝ) (hn : ∀ v ∈ u, ∀ x, 0 ≤ f v x)
    (hu : ∀ v, Uses (Thin.incident H v) (f v)) :
    mean (fun y => ∏ i ∈ u, f i y) ≤ ∏ i ∈ u, rms (f i) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (E → Ω))
  simpa only [rootMean,smooth_all,rms] using contract hc u f hn hu univ x

end Tensor

end Phase
end Ohmic
