module

public import Ohmic.Spin

/-! Absolute row bounds on arbitrary real symmetric hopping. No sign assumption on matrix elements. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Spin

open Classical Net

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
    {T : Spin Ω C} {K t U : ℝ}

theorem Control.kin_swap (h : T.Control K) (v w : Family C b) : T.kinetic v w = T.kinetic w v := by
  rw [kinetic,kinetic,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.sym j i,(psd_inner _).swap]

theorem Control.norm_le (h : T.Control K) (v : Family C b) : |T.kinetic v v| ≤ K * size v := by
  let m := fun i => br innerK (v i) (v i)
  calc
    _ ≤ ∑ i, ∑ j, |T.B i j| * ((m i + m j)/2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hh := (psd_inner _).nn (v i + v j)
      rw [br_add,br_add',br_add',(psd_inner _).swap (v j) (v i)] at hh
      unfold m
      exact abs_le.mpr ⟨by linarith,by linarith [(psd_inner _).twice (v i) (v j)]⟩
    _ ≤ _ := by
      rw [symmetric_sum (fun i j => |T.B i j|) (fun i j => congrArg _ (h.sym i j)),size,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.rows i) ((psd_inner _).nn _)

theorem Control.neg_kin_le (h : T.Control K) (v : Family C b) : -T.kinetic v v ≤ K * size v :=
  (neg_le_abs _).trans (h.norm_le _)

theorem Control.kin_le (h : T.Control K) (v : Family C b) : T.kinetic v v ≤ K * size v :=
  (le_abs_self _).trans (h.norm_le _)

theorem Control.penalty_nn (h : T.Control K) (v : Family C b) : 0 ≤ T.penalty v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.cost i) ((psd_inner _).nn _)

theorem Control.stability (h : T.Control K) (ht : 0 ≤ t) (hu : 0 ≤ U) (v : Family C b) :
    -(t*K)*size v ≤ T.energy t U v := by
  have ha : 0 ≤ T.fieldEnergy v := Finset.sum_nonneg fun _ _ => (psd_energy _ _).nn _
  rw [energy]
  linarith only [ha,mul_nonneg hu (h.penalty_nn v),mul_le_mul_of_nonneg_left (h.kin_le v) ht]

theorem Control.estimate (h : T.Control K) (ht : 0 ≤ t) (hu : 0 ≤ U) (v : Family C b) :
    T.bottom b t U * size v ≤ T.energy t U v := by
  rcases (size_nn v).eq_or_lt with hv|hv
  · have hh := h.stability ht hu v
    rw [← hv,mul_zero] at hh ⊢
    exact hh
  apply (le_div_iff₀ hv).mp
  refine csInf_le ?_ ⟨v,hv,rfl⟩
  refine ⟨-(t*K),?_⟩
  rintro y ⟨w,hw,rfl⟩
  exact (le_div_iff₀ hw).mpr (h.stability ht hu w)

end Ohmic.Fock.Spin
