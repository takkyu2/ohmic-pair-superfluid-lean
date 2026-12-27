module

public import Ohmic.Twin

/-! Finite-mesh comparison for an arbitrary nonnegative Fourier remainder. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

open Fock Finset

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

variable [Fintype X]

def paired (p f : X → ℝ) := ∑ x, p x * f x

def totalMass (p : X → ℝ) := ∑ x, p x

omit [AddCommGroup X] in
theorem covariance (p f g : X → ℝ) :
    ∑ x, ∑ y, (f x-f y)*(g x-g y)*(p x*p y) =
    2*(totalMass p*paired p (fun x => f x*g x) - paired p f * paired p g) := by
  have h : (∑ x, ∑ y, p x * (f x*g x) * p y) = totalMass p * paired p (fun x => f x*g x) := by
    simp only [← mul_sum,← sum_mul,paired,totalMass,mul_comm (∑ x, p x)]
  have h' : (∑ x, ∑ y, p x * (p y * (f y*g y))) = totalMass p * paired p (fun x => f x*g x) := by
    simp only [← mul_sum,← sum_mul,paired,totalMass]
  have k : (∑ x, ∑ y, p x*f x*(p y*g y)) = paired p f * paired p g := by
    simp only [← mul_sum,← sum_mul,paired]
  have k' : (∑ x, ∑ y, p x*g x*(p y*f y)) = paired p f * paired p g := by
    simp only [← mul_sum,← sum_mul,paired,mul_comm (∑ x, p x * f x)]
  calc
    _ = ∑ x, ∑ y, (p x*(f x*g x)*p y + p x*(p y*(f y*g y)) -
        p x*f x*(p y*g y) - p x*g x*(p y*f y)) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [sum_sub_distrib,sum_add_distrib,h,h',k,k']; ring

theorem ginibre (hx : OddOrder X) {p : X → ℝ} (hp : Twin p) (χ ψ : Ch X) :
    paired p (cs χ) * paired p (cs ψ) ≤ totalMass p * paired p (fun x => cs χ x * cs ψ x) := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ zero_lt_two
  rw [← covariance,← duplicate hx]
  have h := PSD.nn hp (∑ x, (2*(χ x).im*(ψ x).im) • ket x)
  rw [br_sum] at h
  simp only [br_smul,br_sum',br_smul',br_kk] at h
  refine h.trans_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [cs_gap,cs_gap]
  ring

def Safe (r : X → ℝ) : Prop :=
  ∀ (L : (X → ℝ) →ₗ[ℝ] ℝ), (∀ χ : Ch X, 0 ≤ L (cs χ)) → 0 ≤ L r

omit [Fintype X] in
theorem safe_cos (χ : Ch X) : Safe (cs χ) := fun _ h => h χ

omit [Fintype X] in
theorem safe_one : Safe (fun _ : X => 1) := by
  convert safe_cos (1 : Ch X) using 1
  funext x
  simp [cs]

omit [Fintype X] in
theorem Safe.add {r s : X → ℝ} (hr : Safe r) (hs : Safe s) : Safe (fun x => r x + s x) := by
  intro L h
  change 0 ≤ L (r+s)
  rw [map_add]
  exact add_nonneg (hr L h) (hs L h)

theorem Safe.mul {r s : X → ℝ} (hr : Safe r) (hs : Safe s) : Safe (fun x => r x * s x) := by
  intro L h
  let M (r : X → ℝ) := L.comp (LinearMap.mul ℝ (X → ℝ) r)
  change 0 ≤ M r s
  apply hs
  intro χ
  change 0 ≤ L (r * cs χ)
  rw [mul_comm]
  apply hr (M (cs χ))
  intro ψ
  have he : (cs χ * cs ψ : X → ℝ) =
      (1/2:ℝ) • (cs (χ * ψ) + cs (χ * ψ⁻¹)) := by
    funext x
    simp [cs,AddChar.inv_apply,AddChar.map_neg_eq_conj,Complex.mul_re]
    ring
  change 0 ≤ L (cs χ * cs ψ)
  rw [he,map_smul,map_add,smul_eq_mul]
  exact mul_nonneg (by norm_num) (add_nonneg (h _) (h _))

omit [Fintype X] in
theorem Safe.fsum {ι : Type} (s : Finset ι) {r : ι → X → ℝ} (hr : ∀ i ∈ s, Safe (r i)) :
    Safe (fun x => ∑ i ∈ s, r i x) := by
  intro L h
  have he : (fun x => ∑ i ∈ s, r i x) = ∑ i ∈ s, r i := by ext; simp
  rw [he,map_sum]
  exact sum_nonneg fun i hi => hr i hi L h

omit [Fintype X] in
theorem Safe.scale {r : X → ℝ} (hr : Safe r) {b : ℝ} (hb : 0 ≤ b) : Safe (fun x => b*r x) := by
  intro L h
  change 0 ≤ L (b • r)
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg hb (hr L h)

theorem Safe.limit {ι : Type} {l : Filter ι} [l.NeBot] {r : ι → X → ℝ} {w : X → ℝ}
    (hr : ∀ᶠ i in l, Safe (r i)) (hw : ∀ x, Tendsto (fun i => r i x) l (𝓝 (w x))) :
    Safe w := by
  intro L h
  exact ge_of_tendsto ((L.continuous_of_finiteDimensional.tendsto w).comp
    (tendsto_pi_nhds.mpr hw)) (hr.mono fun i hi => hi L h)

theorem compare (hx : OddOrder X) {p r : X → ℝ} (hp : Twin p) (hr : Safe r) (χ : Ch X) :
    paired p (cs χ) * totalMass (fun x => p x*r x) ≤
      totalMass p * paired (fun x => p x*r x) (cs χ) := by
  let L : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q => totalMass p * (∑ x, p x*(cs χ x*q x)) - paired p (cs χ)*paired p q
      map_add' := fun a b => by simp [paired,mul_add,sum_add_distrib]; ring
      map_smul' := fun c a => by
        simp only [Pi.smul_apply,smul_eq_mul,paired,RingHom.id_apply]
        simp_rw [mul_left_comm _ c,← mul_sum]
        ring }
  have h := hr L (fun ψ => sub_nonneg.mpr (ginibre hx hp χ ψ))
  apply sub_nonneg.mp
  convert h using 1
  simp only [L,LinearMap.coe_mk,AddHom.coe_mk,paired,totalMass,mul_assoc,mul_comm (r _)]

end Phase
end Ohmic
