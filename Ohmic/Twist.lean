module

public import Ohmic.Chain

/-! Seam comparison by freezing both arguments of the doubled kernel at the same field. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {X T : Type} [AddCommGroup X] [AddCommGroup T] [Fintype X] [Fintype T]

def sliceSum (p : X × T → ℝ) (a : T) := ∑ x, p (x,a)

theorem seam_cos (hx : OddOrder X) {p : X × T → ℝ} (hp : Twin p) (a : T) (χ : Ch (X × T)) :
    sliceSum (fun z => p z * cs χ z) (a+a) * sliceSum p 0 ≤
      sliceSum (fun z => p z * cs χ z) 0 * sliceSum p (a+a) := by
  let u (x : X) := (χ (x,a)).im
  have h := PSD.nn hp (∑ x, u x • ket (x,a))
  rw [br_sum] at h
  simp only [br_smul,br_sum',br_smul',br_kk,Prod.mk_add_mk,Prod.mk_sub_mk,sub_self] at h
  apply sub_nonneg.mp
  unfold sliceSum
  rw [mul_comm (∑ x, p (x,0)*_),sum_mul,sum_mul,← sum_sub_distrib]
  simp only [mul_sum,← sum_sub_distrib]
  rw [← duplicate hx (fun x y =>
      p (x,a+a) * (p (y,0) * cs χ (y,0)) - p (x,a+a)*cs χ (x,a+a)*p (y,0))]
  refine (mul_nonneg zero_le_two h).trans_eq ?_
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have he := cs_gap χ (x,a) (y,a)
  simp only [Prod.mk_add_mk,Prod.mk_sub_mk,sub_self] at he
  unfold u
  linear_combination (p (x+y,a+a) * p (x-y,0)) * he

theorem seam (hx : OddOrder X) (ht : OddOrder T) {p r : X × T → ℝ}
    (hp : Twin p) (hr : Safe r) (a : T) :
    sliceSum (fun z => p z * r z) a * sliceSum p 0 ≤
      sliceSum (fun z => p z * r z) 0 * sliceSum p a := by
  let L : (X × T → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun s => sliceSum (fun z => p z*s z) 0 * sliceSum p a -
        sliceSum (fun z => p z*s z) a * sliceSum p 0
      map_add' := fun s t => by simp [sliceSum,mul_add,add_mul,sum_add_distrib]; ring
      map_smul' := fun c s => by
        simp only [Pi.smul_apply,smul_eq_mul,sliceSum,RingHom.id_apply]
        simp_rw [mul_left_comm _ c,← mul_sum]
        ring }
  have hi : Function.Injective (fun b : T => b+b) :=
    fun b c h => sub_eq_zero.mp (ht _ (by dsimp at h; rw [show b-c+(b-c)=b+b-(c+c) by abel,h,sub_self]))
  obtain ⟨b,hb⟩ := (Finite.injective_iff_surjective.mp hi) a
  apply sub_nonneg.mp
  apply hr L
  intro χ
  change 0 ≤ sliceSum (fun z => p z*cs χ z) 0 * sliceSum p a -
    sliceSum (fun z => p z*cs χ z) a * sliceSum p 0
  rw [← hb]
  exact sub_nonneg.mpr (seam_cos hx hp b χ)

namespace Ferro
variable {w : ℤ → ℝ} {b t r : ℝ}

theorem normalize (ht : 0 < t) : Ferro (Bessel.B t) (Real.exp (-(2*t)) / Bessel.I t 0) :=
  (cosine ht).divide (Bessel.pos ht _)

def floorCore (t r : ℝ) := Real.exp (-(2*t)) * (Real.exp (-(2*r)) / Bessel.I r 0)^2

theorem core (ht : 0 < t) (hr : 0 < r) :
    Ferro (Bessel.core t r) (floorCore t r) := by
  unfold Bessel.core floorCore
  simp only [sq]
  exact (cosine ht).series ((normalize hr).series (normalize hr))

theorem safe (h : Ferro w b) (χ : Ch X) : Safe (bond w χ) :=
  bond_safe h.wt h.sym χ

theorem full (h : Ferro w b) (χ : Ch X) (x : X) : 0 < bond w χ x :=
  h.pos.trans_le (h.lower _ _)

end Ferro

end Phase
end Ohmic
