module

public import Ohmic.Products

/-! Normalized comparison functionals and the average seam deficit. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {X T : Type} [AddCommGroup X] [AddCommGroup T] [Fintype X] [Fintype T]

theorem mean_pos {A : Type} [Fintype A] [Nonempty A] {p : A → ℝ} (h : ∀ x, 0 < p x) :
    0 < mean p := mul_pos (by positivity) (sum_pos (fun i _ => h i) univ_nonempty)

theorem mean_mono {A : Type} [Fintype A] {p q : A → ℝ} (h : ∀ x, p x ≤ q x) :
    mean p ≤ mean q := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

theorem meanL {A : Type} [Fintype A] (c : ℝ) (p : A → ℝ) :
    mean (fun i => c * p i) = c * mean p := by rw [mean,mean,← mul_sum,mul_left_comm]

theorem meanR {A : Type} [Fintype A] (p : A → ℝ) (c : ℝ) :
    mean (fun i => p i * c) = mean p * c := by rw [mean,mean,← sum_mul,mul_assoc]

theorem mean_prod {A B : Type} [Fintype A] [Fintype B] (p : A × B → ℝ) :
    mean p = mean (fun y => mean (fun x => p (x,y))) := by
  simp only [mean,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type_right,
    ← mul_sum,mul_assoc]

def averaging (A : Type) [Fintype A] : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun := mean
  map_add' := fun p q => by simp [mean,sum_add_distrib,mul_add]
  map_smul' := fun c p => meanL c p

def fixed (a : T) : (X × T → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun p => mean (fun x => p (x,a))
  map_add' := fun p q => by simp [mean,sum_add_distrib,mul_add]
  map_smul' := fun c p => meanL c (fun x => p (x,a))

namespace Probe

def dipole (hx : OddOrder X) (χ : Ch X) : Probe X where
  z := averaging X
  n :=
    { toFun := fun p => mean (fun x => p x * cs χ x)
      map_add' := fun f g => by simp [mean,add_mul,sum_add_distrib,mul_add]
      map_smul' := fun c f => by simp [mean,mul_sum,mul_assoc,mul_left_comm] }
  pos := mean_pos
  mono := mean_mono
  grows := by
    intro p r hp hr
    have h := mul_le_mul_of_nonneg_left (compare hx hp hr χ)
      (sq_nonneg ((Fintype.card X:ℝ)⁻¹))
    simp only [LinearMap.coe_mk,AddHom.coe_mk,averaging,mean,Pi.mul_apply]
    simp only [paired,totalMass] at h
    convert h using 1 <;> ring

def cut (hx : OddOrder X) (ht : OddOrder T) : Probe (X × T) where
  z := fixed 0
  n := fixed 0 - averaging _
  pos := fun h => mean_pos fun x => h (x,0)
  mono := fun h => mean_mono fun x => h (x,0)
  grows := by
    intro p r hp hr
    let Z := fun (p : X × T → ℝ) a => mean (fun x => p (x,a))
    change (Z p 0 - mean p) * Z (p*r) 0 ≤ Z p 0 * (Z (p*r) 0 - mean (p*r))
    rw [sub_mul,mul_sub,sub_le_sub_iff_left,mean_prod (p*r),mean_prod p,← meanL (Z p 0) (Z (p*r)),← meanR (Z p) (Z (p*r) 0)]
    refine mean_mono fun a => ?_
    have h := mul_le_mul_of_nonneg_left (seam hx ht hp hr a)
      (sq_nonneg ((Fintype.card X:ℝ)⁻¹))
    simp only [Z,mean,Pi.mul_apply]
    simp only [sliceSum] at h
    convert h using 1 <;> ring

end Probe

end Phase
end Ohmic
