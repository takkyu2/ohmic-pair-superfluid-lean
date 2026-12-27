module

public import Ohmic.MirrorCeiling
public import Ohmic.SliceEnergy

/-! The reported pair of occupations agrees almost everywhere with the continuous paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)
variable {x y : Line V M}

def traceWord (x y : Line V M) (n : ℕ) [NeZero n] :=
  record (x.1.start,y.1.start) (tape x n) (tape y n)

def idle (x y : Line V M) (t : ℝ) : Color V M := some (state x t,state y t)

theorem avoid (x : Line V M) :
    ∀ᵐ t ∂unitTime, ∀ j, time x j ≠ t := by
  refine ae_all_iff.mpr fun j => ?_
  rw [ae_iff]
  simp only [ne_eq,not_not]
  have he : {t | time x j = t} = {time x j} := Set.ext fun _ => eq_comm
  rw [he,unitTime,measure_singleton]

theorem report (hx : regular x) (hy : regular y) :
    ∀ᵐ t ∂unitTime, ∀ᶠ n in atTop,
      traceWord x y (n+1) (bin (n+1) t) = idle x y t := by
  have hi : ∀ᵐ t ∂unitTime, t ∈ Set.Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,avoid x,avoid y] with t ht h₁ h₂
  filter_upwards [observe_state hx ht h₁,observe_state hy ht h₂] with n ha hb
  simp [traceWord,record,paint,idle,ha.1,hb.1,ha.2,hb.2]

variable [Fintype V]

theorem level_limit (hx : regular x) (hy : regular y) :
    Tendsto (fun n => (↑(n+1:ℕ):ℝ)⁻¹ * ∑ i, level s ρ u (traceWord x y (n+1) i)) atTop
      (𝓝 (∫ t, level s ρ u (idle x y t) ∂unitTime)) := by
  simp only [← bin_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => levelBound s ρ u M)
    (fun n => ((measurable_of_countable (fun i => level s ρ u (traceWord x y (n+1) i))).comp
      bin_meas).aestronglyMeasurable) (integrable_const _) (fun _ =>
        .of_forall fun _ => (Real.norm_eq_abs _).trans_le (level_le s ρ u _)) ?_
  filter_upwards [report hx hy] with t ht
  exact tendsto_const_nhds.congr' (ht.mono fun _ he => congrArg (level s ρ u) he.symm)

theorem debit_limit (β : ℝ) (hx : regular x) (hy : regular y) :
    Tendsto (fun n => ∑ i, debit s ρ u β (n+1) (traceWord x y (n+1) i)) atTop
      (𝓝 (-(β * ∫ t, level s ρ u (idle x y t) ∂unitTime))) := by
  refine ((level_limit s ρ u hx hy).const_mul β).neg.congr' (.of_forall fun n => ?_)
  simp only [debit,sum_neg_distrib,← sum_div,← mul_sum]
  ring

end Ohmic.Mirror
