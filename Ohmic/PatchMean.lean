module

public import Ohmic.LayerWalk
public import Ohmic.Distance

/-! Uniform finite patches of a slice and their exact squared coefficient cost. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Slice
variable {A I X : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [AddCommGroup X] [Fintype X]

def frequency (e : A → I) (i : I) := mean (fun j => if i = e j then 1 else 0)

theorem frequency_sum (e : A → I) (v : I → ℝ) :
    (∑ i, frequency e i * v i) = mean (fun j => v (e j)) := by
  simp only [frequency,mean,mul_assoc,← mul_sum,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem exact_cost [Nonempty A] {e : A → I} (h : Function.Injective e) :
    ∑ i, frequency e i ^ 2 = (Fintype.card A:ℝ)⁻¹ := by
  have hh (j : A) : frequency e (e j) = (Fintype.card A:ℝ)⁻¹ := by
    simp [frequency,mean,h.eq_iff]
  simp only [sq,frequency_sum,hh,mean_const]

theorem patch (s : Scale) (χ : Ch X) (u : (I → X) → ℝ) {n : ℕ} (hu : ∀ x, 0 ≤ u x)
    (a : ℂ) (ha : ‖a‖ = 1) [Nonempty A] {e : A → I} (h : Function.Injective e)
    (i : Coord n) (m : ℕ) (hm : m ≤ side n) :
    Control (RingChain.loop (step s χ u)) (↑m * slack * (Fintype.card A:ℝ)⁻¹)
      (fun x => mean (fun j => spin χ a (x (i+(m : Coord n)) (e j))))
      (fun x => mean (fun j => spin χ a (x i (e j)))) := by
  have hl (y : I → X) : linear χ a (frequency e) y = mean (fun j => spin χ a (y (e j))) :=
    frequency_sum e _
  simpa only [Control,hl,exact_cost h] using walk s χ u hu a ha (frequency e) i m hm

end Slice

end Phase
end Ohmic
