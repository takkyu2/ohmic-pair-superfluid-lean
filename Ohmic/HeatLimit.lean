module

public import Ohmic.FlowBounds

/-! Diagonal heat regularization converges in quadratic form on the entire coherent span. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Flow

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω} (r : Source Ω) {e : ℝ}

theorem multiplier_limit (i : Ω) :
    Tendsto (fun s : NNReal => c b (s+s) i) (𝓝 0) (𝓝 1) := by
  have h : Continuous (fun s : NNReal => c b (s+s) i) := by
    unfold c Band.dec
    fun_prop
  simpa only [c,Band.dec,zero_add,NNReal.coe_zero,zero_mul,neg_zero,Real.exp_zero]
    using h.tendsto 0

theorem field_limit (e : ℝ) (f g : Cloud b) :
    Tendsto (fun s => H r (s+s) e f g) (𝓝 0) (𝓝 (M r e f g)) := by
  refine tendsto_const_nhds.add ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun i => |shifted r f i * shifted r g i|)
    (.of_forall fun s => (HBM r (s+s) f g).meas.aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun i => ?_)
    (((shiftedBM r f).mul (shiftedBM r g)).abs.int _)
    (.of_forall fun i => ?_)
  · rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_pos (c_pos ..)]
    exact mul_le_of_le_one_left (abs_nonneg _) (c_le ..)
  · simpa only [one_mul] using ((multiplier_limit (b:=b) i).mul_const
      (shifted r f i)).mul_const (shifted r g i)

theorem heat_limit (he : 0 ≤ e) (v : Vec (Cloud b)) :
    Tendsto (fun s => br (energyK r) (D r s e v) (D r s e v) +
      e * br innerK (D r s e v) (D r s e v)) (𝓝 0)
      (𝓝 (br (energyK r) v v + e * br innerK v v)) := by
  simp_rw [DD_energy]
  rw [← br_mul,← br_plus]
  refine br_tendsto (fun f g => ?_) _ _
  have hl := br_limit r (w:=r) he he (ket f) (ket g)
  simp only [DD,br_kk] at hl
  convert (field_limit r e f g).mul hl using 2
  simp only [energyK,M]
  ring

end Ohmic.Fock.Friedrichs
