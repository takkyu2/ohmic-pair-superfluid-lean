module

public import Ohmic.FormClosable

/-! Extend the square root of the contact count to a bounded operator on physical states. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {ρ : Reservoir Ω}
variable {t U K : ℝ} {T : Spin Ω C}

theorem descent {X Y : Type} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (i f : X →ₗ[ℝ] Y) (hi : DenseRange i)
    (c : ℝ) (h : ∀ x, ‖f x‖ ≤ c * ‖i x‖) :
    ∃ B : Y →L[ℝ] Y, ∀ x, B (i x) = f x := by
  let _ := SeminormedAddCommGroup.induced X Y i
  let _ := NormedSpace.induced ℝ X Y i
  let g : X →ₗᵢ[ℝ] Y := ⟨i,fun _ => rfl⟩
  let f' := f.mkContinuous c h
  exact ⟨f'.extend g.toContinuousLinearMap,fun x =>
    f'.extend_eq (e:=g.toContinuousLinearMap) hi g.isometry.isUniformInducing x⟩

def root (T : Spin Ω C) (ρ : Reservoir Ω) : Family C ρ →ₗ[ℝ] Family C ρ where
  toFun v i := Real.sqrt (T.D i) • v i
  map_add' x y := by ext1 i; simp [smul_add]
  map_smul' c x := by ext1 i; simp [smul_comm c]

theorem root_size (hr : T.Control K) (v : Family C ρ) : size (root T ρ v) = T.penalty v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [root,← mul_assoc,← sq,Real.sq_sqrt (hr.cost i)]

theorem contact_operator (hr : T.Control K) {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (i : Family C ρ →ₗ[ℝ] Y) (hi : DenseRange i)
    (hn : ∀ v, ‖i v‖^2 = size v) :
    ∃ B : Y →L[ℝ] Y, ∀ v, ‖B (i v)‖^2 = T.penalty v := by
  let c := ∑ j, T.D j
  have hc : 0 ≤ c := Finset.sum_nonneg fun j _ => hr.cost j
  have hl (v : Family C ρ) : ‖i (root T ρ v)‖ ≤ Real.sqrt c * ‖i v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hc,hn,hn,root_size hr,size,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ((psd_inner _).nn _)
    exact Finset.single_le_sum (f:=T.D) (fun k _ => hr.cost k) (Finset.mem_univ j)
  obtain ⟨B,hB⟩ := descent i (i.comp (root T ρ)) hi (Real.sqrt c) hl
  refine ⟨B,fun v => ?_⟩
  rw [hB,LinearMap.comp_apply,hn,root_size hr]

end Ohmic.Fock.Friedrichs
