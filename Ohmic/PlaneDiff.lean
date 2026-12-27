module

public import Ohmic.Slab

/-! Testing all insertions with the same real vector on both sides. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Slice

variable {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] [DecidableEq I]
variable (s : Scale) (χ : Ch X) (a : ℂ)

theorem plane_sq (ha : ‖a‖ = 1) {R : Ker (I → X)}
    (hR : PSD R) (hr : ∀ x y, 0 ≤ R x y) (c : I → ℝ) :
    (∑ x, ∑ y, R x y * links s χ x y * (linear χ a c y - linear χ a c x)^2) ≤
    (∑ x, ∑ y, R x y * links s χ x y) * (slack * ∑ i, c i^2) := by
  let K := fun x y : (I → X) × I => R x.1 y.1 * extended s χ a x y
  have hK : PSD K := (hR.pull Prod.fst).mul (ext_psd s χ a)
  have test := hK.nn (∑ x : I → X, ∑ i, c i • ket (x,i))
  simp only [br_sum,br_smul] at test
  simp only [br_sum',br_smul',br_kk,K,mul_sum] at test
  apply sub_nonneg.mp
  rw [sum_mul,← sum_sub_distrib]
  refine test.trans (sum_le_sum fun x _ => ?_)
  rw [sum_comm,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  refine le_trans (b := R x y * (∑ i, ∑ j, c i * (c j * extended s χ a (x,i) (y,j)))) ?_ ?_
  · simp only [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  linarith only [mul_le_mul_of_nonneg_left (slab s χ a ha x y c) (hr x y)]

end Slice

end Phase
end Ohmic
