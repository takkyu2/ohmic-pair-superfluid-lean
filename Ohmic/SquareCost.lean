module

public import Ohmic.Quotient

/-! Add the tilts in increasing order. The total exponent is bounded by the sum of squares. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E : Type} [Fintype E] [DecidableEq E] {F : (E → ℂ) → ℂ}
    {R B : ℝ} {u v : E → ℝ} {e : E}

def slopeCost (R B : ℝ) := (B^2+1)/R^2

theorem slope_pos (hR : 0 < R) (B : ℝ) : 0 < slopeCost R B := by
  unfold slopeCost
  positivity

def squareCost (u : E → ℝ) := ∑ i, u i ^ 2

omit [Fintype E] in
theorem Disk.step (h : Disk F R B) (hr : |u e| < R)
    (hu : ∀ i, |u i| ≤ |u e|) (he : ∀ i, i ≠ e → u i = v i) (hz : v e = 0) :
    ‖F (fun i => (u i:ℂ))‖ ≤ Real.exp (slopeCost R B * u e ^ 2) * ‖F (fun i => (v i:ℂ))‖ := by
  by_cases h₀ : u e = 0
  · have hv : u = v := funext fun i => by
      by_cases hi : i = e
      · rw [hi,h₀,hz]
      exact he i hi
    rw [hv,hz]
    simp
  have hM := abs_pos.mpr h₀
  have hv (i) : |v i| ≤ |u e| := by
    by_cases hi : i = e
    · simp [hi,hz]
    rw [← he i hi]
    exact hu _
  have ht := h.ratio hM hr hu hv he
  have hn := h.both_nonzero hM hv (z:=1) (by rw [norm_one]; exact (one_lt_div hM).mpr hr)
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),h.both_real,h.both_real] at ht
  have hid : (B^2+1) * (1/(R/|u e|))^2 = slopeCost R B * u e ^ 2 := by
    rw [one_div,inv_div,div_pow,sq_abs,slopeCost]
    ring
  rw [hid] at ht
  let a := slopeCost R B * u e ^ 2
  have ha : 0 ≤ a := mul_nonneg (slope_pos h.rad _).le (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,← Real.exp_nat_mul]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  norm_num
  linarith [Real.add_one_le_exp (2*a)]

theorem Disk.bound (h : Disk F R B) (hu : ∀ i, |u i| < R) :
    ‖F (fun i => (u i:ℂ))‖ ≤ Real.exp (slopeCost R B * squareCost u) * ‖F 0‖ := by
  suffices ∀ S : Finset E,
      ‖F (fun i => if i ∈ S then (u i:ℂ) else 0)‖ ≤
        Real.exp (slopeCost R B * ∑ i ∈ S, u i ^ 2) * ‖F 0‖ by
    simpa only [mem_univ,ite_true,squareCost] using this univ
  let f (S : Finset E) (i : E) := if i ∈ S then u i else 0
  have hf (U : Finset E) : (fun i => if i ∈ U then (u i:ℂ) else 0) = (fun i => (f U i:ℂ)) := by
    funext i
    by_cases hi : i ∈ U <;> simp [f,hi]
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|hs
    · simp
      rfl
    obtain ⟨e,he,hmax⟩ := exists_max_image S (fun i => |u i|) hs
    have hv : f S e = u e := ite_eq_left he
    have hi := ih (S.erase e) (erase_ssubset he)
    have hg := h.step (u:=f S) (v:=f (S.erase e)) (e:=e) (by rw [hv]; exact hu _) (by
      intro i
      rw [hv]
      by_cases h' : i ∈ S
      · simpa only [f,ite_eq_left h'] using hmax i h'
      simp [f,h']) (fun i h' => by simp [f,h']) (by simp [f])
    rw [hf] at hi
    rw [hf,← add_sum_erase S _ he,mul_add,Real.exp_add,mul_assoc]
    rw [hv] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)

end Clock.Dyson

end Phase
end Ohmic
