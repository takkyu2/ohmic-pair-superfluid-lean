module

public import Ohmic.FlowBounds
public import Ohmic.SpinKinetic
public import Ohmic.Upper

/-! Two-sided time slice and comparison with the exact form bottom. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

namespace Net

def τ (s : NNReal) : ℝ := ((s+s:NNReal):ℝ)

theorem τ_nn (s : NNReal) : 0 ≤ τ s := (s+s).2

theorem τ_pos {s : NNReal} (hs : 0 < s) : 0 < τ s := by
  unfold τ
  positivity

end Net

open Net Flow

theorem Net.Regular.estimate {V C : Type} [Fintype V] [Fintype C] [MeasurableSpace V]
    [MeasurableSingletonClass V] {T : Net V C} {K p t U : ℝ}
    (hr : T.Regular K) (ht : 0 ≤ t) (hu : 0 ≤ U) (v : Wave V C p) :
    T.bottom p t U * size v ≤ T.energy t U v :=
  hr.control.estimate ht hu v

namespace Spin

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
    {T : Spin Ω C} {K t U : ℝ}

def jump (T : Spin Ω C) (b : Reservoir Ω) (t : ℝ) (s : NNReal) : Family C b →ₗ[ℝ] Family C b where
  toFun v i := v i + (τ s*t) • T.fromNbr v i
  map_add' v w := by ext1 i; simp [fromNbr,smul_add,Finset.sum_add_distrib,add_add_add_comm]
  map_smul' c v := by
    ext1 i
    simp only [Pi.smul_apply,fromNbr,RingHom.id_apply,smul_add,Finset.smul_sum]
    simp only [smul_comm c]

theorem ip_jump (t : ℝ) (s : NNReal) (v w : Family C b) :
    ip v (T.jump b t s w) = ip v w + τ s*t*T.kinetic v w := by
  simp [jump,ip,kinetic,fromNbr,br_sum',Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem jump_sym (hr : T.Control K) (t : ℝ) (s : NNReal) : Symmetric (T.jump b t s) := by
  intro v w
  rw [swap (T.jump b t s v),ip_jump,ip_jump,swap w v,hr.kin_swap w v]

def diag (T : Spin Ω C) (b : Reservoir Ω) (U : ℝ) (s : NNReal) : Family C b →ₗ[ℝ] Family C b where
  toFun v i := Flow.D (T.r i) s (U*T.D i) (v i)
  map_add' v w := by ext1 i; simp
  map_smul' c v := by ext1 i; simp

theorem diag_sym (U : ℝ) (s : NNReal) : Symmetric (T.diag b U s) := by
  intro v w
  simp only [ip,diag,LinearMap.coe_mk,AddHom.coe_mk,D_inner,D_left]

def step (T : Spin Ω C) (b : Reservoir Ω) (t U : ℝ) (s : NNReal) : Family C b →ₗ[ℝ] Family C b :=
  (T.diag b U s).comp ((T.jump b t s).comp (T.diag b U s))

theorem step_sym (hr : T.Control K) (t U : ℝ) (s : NNReal) :
    Symmetric (T.step b t U s) := by
  intro v w
  simp only [step,LinearMap.comp_apply]
  rw [diag_sym,jump_sym hr,← diag_sym U s]

theorem step_eq (t U : ℝ) (s : NNReal) (v : Family C b) :
    ip v (T.step b t U s v) = size (T.diag b U s v) +
      τ s*t*T.kinetic (T.diag b U s v) (T.diag b U s v) := by
  simp only [step,LinearMap.comp_apply]
  rw [diag_sym,ip_jump,ip_self]

theorem step_nn (hr : T.Control K) (ht : 0 ≤ t) {s : NNReal} (hs : τ s*t*K ≤ 1)
    (v : Family C b) : 0 ≤ ip v (T.step b t U s v) := by
  rw [step_eq]
  let u := T.diag b U s v
  linarith only [mul_le_mul_of_nonneg_left (hr.neg_kin_le u) (mul_nonneg (τ_nn s) ht),
    mul_le_mul_of_nonneg_right hs (size_nn u)]

theorem Control.post (hr : T.Control K) (hu : 0 ≤ U) (s : NNReal) (v : Family C b) :
    τ s*(T.fieldEnergy (T.diag b U s v) + U*T.penalty (T.diag b U s v)) ≤
    size v - size (T.diag b U s v) := by
  unfold fieldEnergy penalty size
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc U]
  exact Flow.after _ s (mul_nonneg hu (hr.cost i)) _

theorem Control.pre (hr : T.Control K) (hu : 0 ≤ U) (s : NNReal) (v : Family C b) :
    size v - size (T.diag b U s v) ≤ τ s*(T.fieldEnergy v + U*T.penalty v) := by
  unfold fieldEnergy penalty size
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc U]
  simpa only [τ,diag,LinearMap.coe_mk,AddHom.coe_mk,DD] using
    (Flow.before (T.r i) (s+s) (mul_nonneg hu (hr.cost i)) (v i))

theorem Control.kin_limit (hr : T.Control K) (hu : 0 ≤ U) (v : Family C b) :
    Tendsto (fun s => T.kinetic (T.diag b U s v) (T.diag b U s v))
      (𝓝 0) (𝓝 (T.kinetic v v)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (Flow.br_limit (T.r i) (w := T.r j)
      (mul_nonneg hu (hr.cost i)) (mul_nonneg hu (hr.cost j)) (v i) (v j)).const_mul _

theorem step_upper (hr : T.Control K) (ht : 0 ≤ t) (hu : 0 ≤ U)
    (he : T.bottom b t U ≤ 0) (s : NNReal) (v : Family C b) :
    ip v (T.step b t U s v) ≤ (1 - τ s*T.bottom b t U)*size v := by
  let u := T.diag b U s v
  have hn : size u ≤ size v := Finset.sum_le_sum fun i _ =>
    Flow.contraction (T.r i) s (mul_nonneg hu (hr.cost i)) (v i)
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonpos_left hn he).trans (hr.estimate ht hu u)) (τ_nn s)
  unfold energy at hh
  rw [step_eq]
  linarith only [hh,hr.post hu s v]


end Spin

end Fock
end Ohmic
