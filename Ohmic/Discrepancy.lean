module

public import Ohmic.MirrorTime

/-! Total variation and discrepancy at each observation time of a single clock. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n K N : ℕ}

theorem paired.balanced {x : Stream B n} (h : paired x) : netDiff x = 0 := by
  have hm (z : Slot) : markCharge (hop true) z - markCharge (hop false) z =
      markCharge diff z := by cases z <;> rfl
  rw [netDiff,flux,flux,← sum_sub_distrib]
  exact sum_eq_zero fun i _ => by
    rw [total,total,← sum_sub_distrib]
    simp only [hm]
    exact (h i).2

theorem variation_slot (s) (z : Slot) : |markCharge (hop s) z| ≤ (deg z:ℤ) := by
  cases s <;> rcases z with _|⟨_|_,_|_⟩ <;> decide

theorem visits_flat (x : Stream B n) :
    (visits x:ℤ) = ∑ i : Stamp B n, (deg (x i.1 i.2):ℤ) := by
  simp [visits,Fintype.sum_prod_type]

theorem abs_flux (s) (x : Stream B n) : |flux s x| ≤ (visits x:ℤ) := by
  rw [flux_flat,visits_flat]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => variation_slot s _)

theorem abs_amps (s) (x : Stream B n) (a : Time B n) :
    |amps s x a| ≤ (visits x:ℤ) := by
  rw [amps,cursor_flat,visits_flat]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  split
  · exact variation_slot s _
  simp

theorem few_shadow {x : Stream B n} (h : visits x ≤ K) : shadowing x (2*K+1) := by
  intro d a
  have he : (elapsed a:ℤ) ≤ ↑(B*n) := Int.ofNat_le.mpr (elapsed_bound a)
  have hh : (visits x:ℤ) ≤ K := Int.ofNat_le.mpr h
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (↑(B*n):ℤ)),
    abs_of_nonneg (by positivity : 0 ≤ (elapsed a:ℤ))]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right ((abs_amps d x a).trans hh) (by positivity))
    (mul_le_mul ((abs_flux d x).trans hh) he (by positivity) (by positivity))) ?_
  push_cast
  nlinarith only [show (0:ℤ) ≤ ↑B*n by positivity]

theorem shadowing.mono {x : Stream B n} (h : shadowing x N) (hl : N ≤ K) :
    shadowing x K :=
  fun d a => (h d a).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hl))

theorem screen.balanced {x : Stream B n} {j : ℤ} (h : screen K N j x) :
    netDiff x = 0 := by
  unfold screen at h
  split at h
  · exact h.1.1.balanced
  rw [netDiff,h.1 true,h.1 false,sub_self]

theorem screen.close {x : Stream B n} {j : ℤ} (h : screen K N j x) :
    shadowing x (2*K+1) := by
  unfold screen at h
  split at h
  · exact few_shadow h.1.2.1
  exact h.2.2.mono (by omega)

end Clock

end Phase
end Ohmic
