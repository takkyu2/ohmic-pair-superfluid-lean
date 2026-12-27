module

public import Ohmic.Timetable

/-! Counting the schedules compensates the large bath energy in their two-hop measure. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {b B n N A : ℕ} {C J v a : ℝ}

def reorg (b : ℕ) := (4*b^4)^2

theorem reorg_eq (b : ℕ) : (reorg b:ℝ) = strong b^2 := by simp [reorg,strong,strength]

theorem reorg_pos (hb : 0 < b) : 0 < reorg b := by unfold reorg; positivity

def capacity (J a v : ℝ) := (J^2/1024) * v^4 * Real.exp (-(2*a))

theorem capacity_pos (hj : 0 < J) (hv : 0 < v) (a : ℝ) : 0 < capacity J a v := by
  unfold capacity
  positivity

theorem min_area (h : Enough (B*n) N A) :
    (1:ℝ) ≤ 1024 * (N:ℝ)^2 * width (B*n) N * slack (B*n) N A * A * (cell B n)^2 := by
  have h₀ := h.time
  have hb : 0 < B := Nat.pos_of_ne_zero (fun he => by simp [he] at h₀)
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => by simp [he] at h₀)
  have hv : B*(n+1) ≤ 2*(B*n) := by
    rw [Nat.mul_add,Nat.mul_one]
    linarith [Nat.le_mul_of_pos_right B hn]
  have h₁ : B*(n+1) ≤ 32*N*width (B*n) N := by linarith [h.width_lower]
  have h₂ : B*(n+1) ≤ 32*N*A*slack (B*n) N A := by linarith [h.slack_lower]
  have h₃ : ((B:ℝ)*(n+1)) * (B*(n+1:ℝ)) ≤
      (32*N*(width (B*n) N:ℝ)) * (32*N*A*(slack (B*n) N A:ℝ)) := by
    exact_mod_cast Nat.mul_le_mul h₁ h₂
  unfold cell
  field_simp
  linarith only [h₃]

theorem min_fare (h : Enough (bins b * n) N (reorg b)) (J : ℝ) :
    J^2 / 1024 / (N:ℝ)^2 ≤
      ((width (bins b*n) N : ℝ) * slack (bins b*n) N (reorg b)) * jump b n J ^ 2 := by
  have hh := min_area h
  rw [reorg_eq] at hh
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.events
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by norm_num)]
  unfold jump rate
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg J)]

theorem max_heat (h : Enough (B*n) N A) :
    (A:ℝ) * (cell B n * ↑(N * (2*slack (B*n) N A))) ≤ 1 := by
  have h₀ := h.time
  have hb : 0 < B := Nat.pos_of_ne_zero (fun he => by simp [he] at h₀)
  have hs : slack (B*n) N A * (8*N*A) ≤ B*n := Nat.div_mul_le_self _ _
  have hv : A*(N*(2*slack (B*n) N A)) ≤ B*(n+1) := by
    nlinarith only [hs,Nat.zero_le B]
  rw [cell,mul_left_comm,inv_mul_le_iff₀ (by positivity),mul_one]
  exact_mod_cast hv

theorem convoy_heat (h : Enough (bins b*n) N (reorg b)) (x : Plan (bins b*n) N (reorg b))
    (d : Bool) : strong b^2 * energy (convoy (bins b) n (pace x) d) ≤ N := by
  refine le_trans (mul_le_mul_of_nonneg_left ((h.planned x).energy_le d) (sq_nonneg _))
    (le_trans ?_ (by exact_mod_cast h.events : (1:ℝ) ≤ N))
  simpa only [reorg_eq] using max_heat h

theorem mass_convoy (h : Enough (bins b*n) N (reorg b)) (x : Plan (bins b*n) N (reorg b))
    (d : Bool) (ha : 0 < a) (J v : ℝ) :
    (jump b n J ^ 2 * v^4 * Real.exp (-(2*a))) ^ N ≤
      mass b J a v (convoy (bins b) n (pace x) d) := by
  rw [mass,bare_eq,pay,mul_pow (v ^ _), (h.planned x).count]
  rw [absorb,sq (Real.exp _),← Real.exp_add,mul_pow,mul_pow,← Real.exp_nat_mul,
    ← pow_mul,← pow_mul,← pow_mul]
  rw [Nat.mul_comm N 2,Nat.mul_assoc,mul_comm 2 N]
  ring_nf
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (convoy_heat h x d) ha.le]
  rw [pow_mul,pow_mul v]
  positivity

def train (j : ℤ) (x : Stream B n) :=
  (∀ d, flux d x = j) ∧ j.natAbs ≤ visits x ∧ shadowing x 1

theorem train_mass (h : Enough (bins b*n) N (reorg b)) (d : Bool)
    (ha : 0 < a) (hj : 0 < J) (v : ℝ) :
    (capacity J a v / (N:ℝ)^2)^N ≤
      ∑ y : Tape b n, mass b J a v y * bit (train (N * orient d) y) := by
  let f := fun x : Plan (bins b*n) N (reorg b) => convoy (bins b) n (pace x) d
  let w := jump b n J ^ 2 * v^4 * Real.exp (-(2*a))
  have hh (x) : train (N * orient d) (f x) := by
    refine ⟨(h.planned x).flux_eq d,?_,(h.planned x).close d⟩
    rw [show f x = convoy (bins b) n (pace x) d from rfl,(h.planned x).count]
    cases d <;> simp [orient] <;> omega
  have he : (∑ _ : Plan (bins b*n) N (reorg b), w^N) =
      ((width (bins b*n) N:ℝ) * slack (bins b*n) N (reorg b) * w)^N := by
    simp [Plan,mul_pow]
  have hm : capacity J a v / (N:ℝ)^2 ≤ (width (bins b*n) N:ℝ) *
      slack (bins b*n) N (reorg b) * w := by
    unfold capacity w
    simp only [mul_div_right_comm]
    linarith only [mul_le_mul_of_nonneg_right (min_fare h J)
      (show 0 ≤ v^4 * Real.exp (-(2*a)) by positivity)]
  refine le_trans ((pow_le_pow_left₀ (by unfold capacity; positivity) hm N).trans_eq he.symm) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (fun _ _ _ => mul_nonneg (mul_nonneg (bare_nn b hj.le _) (sq_nonneg _)) (bit_nn _)))
  rw [sum_image (convoy_inj h d).injOn]
  refine sum_le_sum fun x _ => ?_
  rw [bit_true (hh x),mul_one]
  exact mass_convoy h x d ha J v

theorem train_signed (j : ℤ) (h : Enough (bins b*n) j.natAbs (reorg b))
    (ha : 0 < a) (hj : 0 < J) (v : ℝ) :
    (capacity J a v / (j.natAbs:ℝ)^2)^j.natAbs ≤
      ∑ y : Tape b n, mass b J a v y * bit (train j y) := by
  by_cases h₀ : 0 ≤ j
  · simpa [orient,Int.natCast_natAbs,abs_of_nonneg h₀] using train_mass h true ha hj v
  simpa [orient,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h₀)] using train_mass h false ha hj v

end Clock

end Phase
end Ohmic
