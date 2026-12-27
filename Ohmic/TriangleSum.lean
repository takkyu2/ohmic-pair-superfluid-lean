module

public import Ohmic.Delay

/-! Sharp deterministic bounds on the integrated area of a doublet. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {l : ℝ}

def seriesCost (l : ℝ) (j : ℕ) :=
  ∑ i ∈ range j, Real.exp (-(l * (i+1)))

def triangleCost (l : ℝ) (n : ℕ) := ∑ j ∈ range n, seriesCost l j

theorem triangle_delay (l : ℝ) (n : ℕ) :
    ∑ p : Span n, Real.exp (-(l * delay p)) = triangleCost l n := by
  let s : Finset (ℕ × ℕ) := (range n).biUnion fun j =>
    (range j).image fun i => (j,i)
  let f (z : ℕ × ℕ) := Real.exp (-(l * (z.2+1)))
  have hs (z : ℕ × ℕ) : z ∈ s ↔ z.1 < n ∧ z.2 < z.1 := by
    rcases z with ⟨a,b⟩
    simp [s]
  have he : ∑ p ∈ s, f p = triangleCost l n := by
    unfold s
    rw [sum_biUnion]
    · exact sum_congr rfl fun j _ => sum_image (by intro i _ k _ h; exact (Prod.mk.inj h).2)
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨c,_,hc⟩ := mem_image.mp hj
    exact hij (Prod.mk.inj hc).1.symm
  rw [← he]
  refine sum_bij (fun p _ => (p.val.2.val,delay p - 1)) ?_ ?_ ?_ ?_
  · intro p _
    have := p.property
    rw [hs]
    unfold delay
    dsimp
    omega
  · intro p _ q _ heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    unfold delay at h₂
    have := p.property
    have := q.property
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext h₁))
  · rintro ⟨j,i⟩ h
    rw [hs] at h
    dsimp at h
    refine ⟨⟨(⟨j-i-1,by omega⟩,⟨j,h.1⟩),by simp; omega⟩,mem_univ _,?_⟩
    simp only [delay,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩
  intro p _
  have : 1 ≤ delay p := by have := p.property; unfold delay; omega
  simp [f,Nat.cast_sub this]

theorem geom_eq (u l : ℝ) (n : ℕ) : geom u l n = u^2 * triangleCost l n := by
  rw [geom,← mul_sum,triangle_delay]

theorem recurrence (l : ℝ) (j : ℕ) :
    (Real.exp l - 1) * seriesCost l j = 1 - Real.exp (-(l * j)) := by
  have h (i : ℕ) : (Real.exp l - 1) * Real.exp (-(l * (i+1))) =
      Real.exp (-(l * i)) - Real.exp (-(l * (i+1))) := by
    rw [sub_mul,one_mul,← Real.exp_add,show l + -(l * (i+1)) = -(l*i) by ring]
  rw [seriesCost,mul_sum]
  simp only [h]
  have hh := sum_range_sub' (fun i : ℕ => Real.exp (-(l * i))) j
  simpa using hh

theorem series_nn (l : ℝ) (j : ℕ) : 0 ≤ seriesCost l j :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem series_upper (l : ℝ) (j : ℕ) : l * seriesCost l j ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp l) (series_nn l j)
  linarith only [h,recurrence l j,Real.exp_pos (-(l*j))]

theorem series_lower (hl : 0 < l) (j : ℕ) :
    1-l-Real.exp (-(l*j)) ≤ l * seriesCost l j := by
  have he := Real.add_one_le_exp (-l)
  have h₁ := mul_le_mul_of_nonneg_right (show 1-Real.exp (-l) ≤ l by linarith) (series_nn l j)
  have h₂ := congrArg (Real.exp (-l) * ·) (recurrence l j)
  rw [← mul_assoc,mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))
    (Real.exp_pos (-(l*j))).le
  linarith only [he,h₁,h₂,h₃]

theorem triangle_upper (l : ℝ) (n : ℕ) : l * triangleCost l n ≤ n := by
  rw [triangleCost,mul_sum]
  simpa using sum_le_sum (s:=range n) fun j _ => series_upper l j

theorem triangle_lower (hl : 0 < l) (n : ℕ) :
    n*(1-l)-(1+1/l) ≤ l * triangleCost l n := by
  have h := sum_le_sum (s:=range n) fun j _ => series_lower hl j
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at h
  refine le_trans (sub_le_sub_left ?_ _) h
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => Real.exp (-(l * j)))
    (range_mono (Nat.le_succ n)) (fun _ _ _ => (Real.exp_pos _).le)
  refine h₁.trans ?_
  rw [sum_range_succ',Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,add_comm]
  refine add_le_add le_rfl ?_
  simp only [Nat.cast_add_one]
  rw [le_div_iff₀ hl,mul_comm]
  exact series_upper l n

end Clock

end Phase
end Ohmic
