module

public import Ohmic.PulseLower
public import Ohmic.Scalar

/-! Affordable lower mass of each bounded pair current, with a cap on the total number of marks. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {b n K N : ℕ} {v a θ J t w T : ℝ} {τ : Time (bins b) n → ℝ}

abbrev Tape (b n : ℕ) := Stream (bins b) n

def bare (b : ℕ) (J : ℝ) (x : Tape b n) := weight (strength b) (4*J) x

def pay (b : ℕ) (a v : ℝ) (x : Tape b n) :=
  v^visits x * absorb (a * strong b ^ 2) x

def mass (b : ℕ) (J a v : ℝ) (x : Tape b n) := bare b J x * pay b a v x ^ 2

def lowWord (K N : ℕ) (x : Stream b n) :=
  paired x ∧ visits x ≤ K ∧ (flux true x).natAbs ≤ N

theorem bare_eq (b : ℕ) (J : ℝ) (x : Tape b n) : bare b J x = jump b n J ^ visits x := by
  rw [bare,weight,jump_eq]

theorem bare_nn (b : ℕ) (hj : 0 ≤ J) (x : Tape b n) : 0 ≤ bare b J x :=
  weight_nn (by unfold strength; positivity) (by positivity) x

theorem bare_mono {L : ℝ} (b : ℕ) (hj : 0 ≤ J) (h : J ≤ L) (x : Tape b n) :
    bare b J x ≤ bare b L x := by
  simp only [bare_eq,jump,rate]
  have h₁ : 0 ≤ strong b := by unfold strong strength; positivity
  have h₂ : 0 ≤ cell (bins b) n := by unfold cell; positivity
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h h₁) h₂) _

theorem pay_nn (b : ℕ) (a : ℝ) (hv : 0 ≤ v) (x : Tape b n) : 0 ≤ pay b a v x :=
  mul_nonneg (pow_nonneg hv _) (absorb_pos ..).le

theorem pay_cap (b : ℕ) (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : θ ≤ a) (x : Tape b n) :
    pay b a v x ≤ absorb (θ * strong b^2) x :=
  (mul_le_of_le_one_left (absorb_pos ..).le (pow_le_one₀ hv hv')).trans
    (absorb_anti (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) _)

theorem pay_modest (b : ℕ) (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 3/4 ≤ a) (x : Tape b n) :
    pay b a v x ≤ modest b x :=
  (pay_cap b hv hv' ha x).trans (absorb_anti (by unfold strong; linarith) _)

theorem pay_small (b : ℕ) (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 3/4 ≤ a) (x : Tape b n) :
    pay b a v x ^ 2 ≤ modest b x := by
  have h := pay_modest b hv hv' ha x
  have hu : modest b x ≤ 1 := absorb_le (by positivity) _
  rw [sq]
  exact (mul_le_of_le_one_right (pay_nn b a hv x) (h.trans hu)).trans h

theorem pulses_mass_eq (b : ℕ) (J a v : ℝ) (x : Tape b n) :
    pulses (jump b n (J*v^2)) (cooling b n a) x =
      if paired x then mass b J a v x else 0 := by
  rw [cooling,pulses_eq]
  have he : jump b n (J*v^2) = jump b n J * v^2 := by unfold jump rate; ring
  simp only [mass,pay,bare_eq,absorb,he,mul_pow,← pow_mul,Nat.mul_comm 2 (visits x)]
  split
  · rw [sq (Real.exp _),← Real.exp_add]
    ring_nf
  exact rfl

theorem pulses_mono (b : ℕ) (a : ℝ) {j : ℝ} (hj : 0 ≤ j) (hu : j ≤ J) (x : Tape b n) :
    pulses (jump b n j) (cooling b n a) x ≤ pulses (jump b n J) (cooling b n a) x := by
  rw [cooling,pulses_eq,pulses_eq]
  split
  · simp only [← bare_eq]
    exact mul_le_mul_of_nonneg_right (bare_mono b hj hu x) (absorb_pos ..).le
  exact le_rfl

theorem low_mass_bound (h : Warm b n (4*J) T w τ) (hw : w ≤ 1/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 3/4 ≤ a) (ht : 0 < t)
    (he : t ≤ effective b n (J*v^2) a) {j : ℤ} (hj : j.natAbs ≤ N) (K : ℕ) :
    Real.exp (2*t) * Bessel.I t j - bernoulliError (bins b) t - envelope T / 2^K ≤
      ∑ x : Tape b n, mass b J a v x * bit (lowWord K N x ∧ flux true x = j) := by
  have hJ : 0 < J := by linarith [h.j]
  have hv0 : 0 < v := hv.lt_of_ne (by
    intro hh
    have h₀ : effective b n (J*v^2) a = 0 := by
      rw [effective_eq h.scale.pos (by linarith : 0 < a)]
      simp [← hh]
    linarith)
  obtain ⟨j',⟨hj',hu⟩,he'⟩ := tune h.scale.pos (by positivity) (by linarith : 0 < a) ht he
  have hj₀ : 0 ≤ jump b n j' := by unfold jump rate strong strength cell; positivity
  have hp := pulse_lower (bins_pos h.scale.pos) ht hj₀ (l:=cooling b n a) he' j
  have hk := tail_bound h hw K
  refine sub_le_iff_le_add.mpr (hp.trans (le_trans ?_ (add_le_add le_rfl hk)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hm : 0 ≤ mass b J a v x := mul_nonneg (bare_nn b hJ.le x) (sq_nonneg _)
  have hz : 0 ≤ bare b J x * (modest b x * bit (K ≤ visits x)) :=
    mul_nonneg (bare_nn b hJ.le x) (mul_nonneg (absorb_pos ..).le (bit_nn _))
  refine le_trans (mul_le_mul_of_nonneg_right (pulses_mono b a hj' hu x) (bit_nn _)) ?_
  rw [pulses_mass_eq]
  by_cases h₁ : paired x
  · rw [ite_eq_left h₁]
    by_cases h₂ : flux true x = j
    · rw [bit_true h₂,mul_one]
      by_cases h₃ : visits x ≤ K
      · rw [bit_true (show lowWord K N x ∧ flux true x = j from
          ⟨⟨h₁,h₃,by rw [h₂]; exact hj⟩,h₂⟩),mul_one]
        exact le_add_of_nonneg_right hz
      rw [bit_true (show K ≤ visits x by omega),mul_one]
      exact le_add_of_nonneg_of_le (mul_nonneg hm (bit_nn _))
        (mul_le_mul_of_nonneg_left (pay_small b hv hv' ha x) (bare_nn b hJ.le x))
    rw [bit_false h₂,mul_zero]
    exact add_nonneg (mul_nonneg hm (bit_nn _)) hz
  rw [ite_eq_right h₁,zero_mul]
  exact add_nonneg (mul_nonneg hm (bit_nn _)) hz

end Clock

end Phase
end Ohmic
