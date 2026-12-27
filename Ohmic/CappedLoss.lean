module

public import Ohmic.Stack

/-! The bounded part of the reference loss suffices. A twisted pair contributes four in the limit. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [Fintype V] {w : ℤ → ℝ}
    (A : E → V → ℤ) (a : E → ℤ)

def capped (w : ℤ → ℝ) (A : E → V → ℤ) (a : E → ℤ) (k : ℕ) (j : E → ℤ) :=
  currents w j * scope (net A) k j * min (chord k (2*tally a j)) 4

theorem cap_nn (hw : Weight w) (k : ℕ) (j : E → ℤ) : 0 ≤ capped w A a k j :=
  mul_nonneg (mul_nonneg ((current_weight hw).nn _) (bit_nn _))
    (le_min (chord_nn ..) (by norm_num))

theorem cap_le (hw : Weight w) (k : ℕ) (j : E → ℤ) :
    capped w A a k j ≤ currents w j * 4 :=
  mul_le_mul (mul_le_of_le_one_right ((current_weight hw).nn _) (bit_le _))
    (min_le_right ..) (le_min (chord_nn ..) (by norm_num)) ((current_weight hw).nn _)

theorem cap_sum (hw : Weight w) (k : ℕ) : Summable (capped w A a k) :=
  .of_nonneg_of_le (cap_nn A a hw k) (cap_le A a hw k) ((current_weight hw).sum.mul_right _)

theorem cap_four (x : ℤ) : min (((2*x:ℤ):ℝ)^2) 4 = bit (x ≠ 0) * 4 := by
  by_cases hx : x = 0
  · simp [hx,bit]
  have h := integer_bit x
  rw [bit_true hx] at h
  rw [bit_true hx,one_mul,min_eq_right]
  push_cast
  linarith

theorem cap_limit (hw : Weight w) :
    Tendsto (fun k => ∑' j, capped w A a k j) atTop (𝓝 (Planar.wound w A a * 4)) := by
  rw [Planar.wound,← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence ((current_weight hw).sum.mul_right 4)
    (fun j => ?_) ?_
  · have h := ((scope_limit (net A j)).const_mul (currents w j)).mul
      ((chord_limit (2*tally a j)).min (tendsto_const_nhds (x:=4)))
    simpa only [capped,scope,cap_four,mul_assoc] using h
  exact .of_forall fun k j => by
    rw [Real.norm_of_nonneg (cap_nn A a hw _ _)]
    exact cap_le A a hw k j

theorem cap_under (hw : Weight w) (hs : Mirror w) {k : ℕ} (hk : 0 < k) :
    ∑' j, capped w A a k j ≤ loss (cutAction w A a k) := by
  have he := loss_sum (current_weight hw) (cut_expansion hw hs A a k) hk
  rw [← he.tsum_eq]
  exact (cap_sum A a hw k).tsum_le_tsum (fun j =>
    mul_le_mul_of_nonneg_left (min_le_left ..)
      (mul_nonneg ((current_weight hw).nn _) (bit_nn _))) he.summable

end Clock.Dyson

end Phase
end Ohmic
