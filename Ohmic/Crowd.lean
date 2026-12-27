module

public import Ohmic.Driven

/-! Tilt by the actual jump count to detect the absence of isolated neutral doublets. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {E G : Type} [Fintype E] [AddCommGroup G] [DecidableEq G]
    {C B T J a : ℝ} {n : ℕ} {d : E → Mark → G}

def irregular (d : E → Mark → G) (x : Trace E n) :=
  3 ≤ number x ∨ total (charge d) x ≠ 0

theorem anchor_mul (a C B J : ℝ) (x : Trace E n) :
    anchored d C B (a*J) x = a ^ number x * anchored d C B J x := by
  have he : rate C B (a*J) n = a * rate C B J n := by unfold rate; ring
  simp only [anchored,pinned,weight_trace,he,mul_pow,mul_assoc,meanL]

theorem anchor_ge (h : Regime C B T n) (hj : 0 ≤ J) (ha : 1 ≤ a)
    (x : Trace E n) (k : ℕ) :
    a^k * (anchored d C B J x * bit (k ≤ number x)) ≤ anchored d C B (a*J) x := by
  rw [anchor_mul]
  by_cases hn : k ≤ number x
  · rw [bit_true hn,mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hn) (anchor_nn h hj _)
  rw [bit_false hn,mul_zero,mul_zero]
  exact mul_nonneg (pow_nonneg (by linarith) _) (anchor_nn h hj _)

theorem anchor_tail (h : Regime C B T n) (ht : 0 < T) (hj : 0 < J) (ha : 1 ≤ a)
    (hm : 12 * (Fintype.card E:ℝ) * (a*J) ≤ T) (hd : ∀ e m, d e m ≠ 0) (k : ℕ) :
    ∑ x : Trace E n, anchored d C B J x * bit (k ≤ number x) ≤ fullCost C B T / a^k := by
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < a) k),mul_comm,mul_sum]
  exact (sum_le_sum fun i _ => anchor_ge h hj.le ha i k).trans
    (anchored_sum h ht (mul_pos (by linarith) hj) hm hd)

theorem anchor_bad (h : Regime C B T n) (ht : 0 < T) (hj : 0 < J) (ha : 1 ≤ a)
    (hm : 12 * (Fintype.card E:ℝ) * J ≤ T) (hd : ∀ e m, d e m ≠ 0)
    (h' : Regime C B (a*T) n) :
    ∑ x : Trace E n, anchored d C B J x * bit (irregular d x) ≤
      openCost C B T + fullCost C B (a*T) / a^3 := by
  have hap : 0 < a := by linarith
  have hm' : 12 * (Fintype.card E:ℝ) * (a*J) ≤ a*T := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hm hap.le
  have hs := add_le_add (anchored_open h ht hj hm hd)
    (anchor_tail h' (mul_pos hap ht) hj ha hm' hd 3)
  rw [← sum_add_distrib] at hs
  refine le_trans (sum_le_sum fun i _ => ?_) hs
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    unfold irregular bit
    split_ifs <;> norm_num
    tauto) (anchor_nn h hj.le _)

omit [DecidableEq G] in
theorem one_jump (hd : ∀ e m, d e m ≠ 0) {x : Trace E n}
    (hx : number x = 1) : total (charge d) x ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, size (x i) ≠ 0 := by
    by_contra! he
    simp [number,he] at hx
  rw [number,← add_sum_erase _ _ (mem_univ i)] at hx
  have hz : ∑ j ∈ univ.erase i, size (x j) = 0 := by omega
  rw [total,← add_sum_erase _ _ (mem_univ i),sum_eq_zero,add_zero]
  · exact charge_one (by omega) hd
  intro j hj
  exact charge_zero ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j hj) d

omit [DecidableEq G] in
theorem allowed (hd : ∀ e m, d e m ≠ 0) {x : Trace E n} (hx : ¬ irregular d x) :
    (number x = 0 ∨ number x = 2) ∧ total (charge d) x = 0 := by
  have hq := not_ne_iff.mp (not_or.mp hx).2
  have hn : number x ≠ 1 := fun h => one_jump hd h hq
  have := (not_or.mp hx).1
  exact ⟨by omega,hq⟩

end Clock

end Phase
end Ohmic
