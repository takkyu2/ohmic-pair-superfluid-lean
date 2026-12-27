module

public import Ohmic.HeatLimit
public import Ohmic.Transfer
public import Ohmic.SpinForm

/-! The heat approximation is bounded by the physical norm and by the diagonal form. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {ρ : Reservoir Ω}
variable {t U K : ℝ} {T : Spin Ω C}

def potential (T : Spin Ω C) (U : ℝ) (v : Family C ρ) :=
  T.fieldEnergy v + U * T.penalty v

def regularized (T : Spin Ω C) (U : ℝ) (s : NNReal) (v : Family C ρ) :=
  potential T U (T.diag ρ U s v)

theorem potential_limit (hr : T.Control K) (hu : 0 ≤ U) (v : Family C ρ) :
    Tendsto (fun s => regularized T U s v) (𝓝 0) (𝓝 (potential T U v)) := by
  simp only [regularized,potential,Spin.fieldEnergy,Spin.penalty,Finset.mul_sum,← Finset.sum_add_distrib]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  simp only [← mul_assoc U]
  exact heat_limit (T.r i) (mul_nonneg hu (hr.cost i)) (v i)

theorem potential_add (hr : T.Control K) (hu : 0 ≤ U) (a b : Family C ρ) :
    potential T U (a+b) ≤ 2 * potential T U a + 2 * potential T U b := by
  have hp : 0 ≤ potential T U (a-b) := add_nonneg
    (Finset.sum_nonneg fun _ _ => (psd_energy _ _).nn _)
    (mul_nonneg hu (Finset.sum_nonneg fun i _ => mul_nonneg (hr.cost i) ((psd_inner _).nn _)))
  have he : potential T U (a+b) + potential T U (a-b) =
      2 * potential T U a + 2 * potential T U b := by
    simp only [potential,Spin.fieldEnergy,Spin.penalty,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,br_add,br_add',br_sub,br_sub']
    ring
  linarith only [he,hp]

theorem approx_le (hr : T.Control K) (hu : 0 ≤ U) {s : NNReal} (hs : 0 < s)
    (v w : Family C ρ) :
    regularized T U s v ≤ 2 * potential T U (v-w) + 2 * ((τ s)⁻¹ * size w) := by
  have h : 0 < τ s := by unfold τ; positivity
  have hl : regularized T U s (v-w) ≤ potential T U (v-w) :=
    le_of_mul_le_mul_left ((hr.post hu s _).trans (hr.pre hu s _)) h
  have hw : regularized T U s w ≤ (τ s)⁻¹ * size w := by
    rw [le_inv_mul_iff₀ h]
    exact (hr.post hu s w).trans (sub_le_self _ (size_nn _))
  have he := potential_add hr hu (T.diag ρ U s (v-w)) (T.diag ρ U s w)
  rw [← map_add,sub_add_cancel] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num))
    (mul_le_mul_of_nonneg_left hw (by norm_num)))

end Ohmic.Fock.Friedrichs
