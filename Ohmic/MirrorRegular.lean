module

public import Ohmic.SliceTrace

/-! Almost every Poisson line has pairwise distinct interior jump times. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice
open Phase.Clock.Dyson (cubeTime)

variable {V : Type} [Fintype V] {M k n : ℕ} [NeZero n]

theorem regular_meas : MeasurableSet {x : Line V M | regular x} := by
  rw [measurableSet_setOfPred]
  apply measurable_from_prod_countable_right
  intro w
  rw [← measurableSet_setOfPred]
  simp only [regular,Function.Injective,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
    measurableSet_Ioo.preimage (measurable_pi_apply _))
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases h : i = j
  · simp [h]
  simp only [h,imp_false]
  exact (measurableSet_eq_fun (f:=fun z : ℕ → ℝ => z i.val)
    (g:=fun z => z j.val) (measurable_pi_apply _) (measurable_pi_apply _)).compl

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem path_regular (r : ℝ) : ∀ᵐ x ∂paths V M r, regular x := by
  have h : MeasurableSet {x : Line V M | ¬regular x} := regular_meas.compl
  rw [ae_iff,paths,Measure.sum_apply_of_countable]
  refine tsum_eq_zero_iff.mpr fun k => ?_
  rw [smul_apply,smul_eq_mul,Measure.map_apply (place_meas k) h,clocks,
    Measure.prod_apply (h.preimage (place_meas k))]
  have he (a : State V M × (Fin k → V × V)) :
      cubeTime k (Prod.mk a ⁻¹' (place k ⁻¹' {x : Line V M | ¬regular x})) = 0 :=
    ae_iff.mp (regular_ae a.1 a.2)
  change _ * (∫⁻ a, cubeTime k (Prod.mk a ⁻¹' (place k ⁻¹' {x : Line V M | ¬regular x}))
    ∂Measure.count) = 0
  simp only [he]
  simp

end Ohmic.Mirror
