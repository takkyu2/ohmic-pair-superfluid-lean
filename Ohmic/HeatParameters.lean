module

public import Ohmic.WellScaled
public import Ohmic.Choices

/-! Perturb the physical rates while keeping the same scalar comparisons. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Recipe

variable {b n : ℕ} {p : Recipe} {J T w r η θ : ℝ}

theorem Valid.increase (h : p.Valid b n) {x : ℝ} (hx : p.J ≤ x) :
    ({p with J := x} : Recipe).Valid b n := by
  refine ⟨h.temp,h.chain,h.prefactor,h.jump.trans_le hx,h.discount,h.one,h.ordered,fun j => ?_⟩
  apply (h.paid j).trans
  unfold pool
  refine sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bare_mono b h.jump.le hx y) (sq_nonneg _)) (bit_nn _)

theorem Ready.change (h : p.Ready b n J T w r η θ)
    {x y : ℝ} (hx : p.J ≤ x) (hx' : x ≤ J) (hy : 0 < y) (hy' : y ≤ w) :
    ({p with J := x} : Recipe).Ready b n J T y r η θ := by
  refine ⟨h.valid.increase hx,{h.warm with low := hy, high := hy'.trans_lt h.warm.high},
    hy'.trans h.wsmall,hx',h.rate,h.small,h.lo,?_,h.rel,h.retained,h.below,
    h.spill_le,h.tight,h.positive⟩
  rw [le_div_iff₀ (by positivity)]
  have hh := (le_div_iff₀ (add_pos zero_lt_one h.warm.low)).mp h.hi
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+y ≤ 1+w) (by linarith [h.lo])).trans hh

end Recipe

namespace Matter

def atBeta (m : Matter) (β : ℝ) : Matter :=
  ⟨m.b,m.blocks,β*m.J,β*m.w,m.d.scale β,Real.sqrt β * m.C⟩

def reference (m : Matter) : Matter := {m with w := m.w/2, d := m.d.spare}

variable {m : Matter} {β : ℝ}

theorem beta_parameters (m : Matter) (hb : 0 < β) :
    (m.atBeta β).hopping = β*m.hopping ∧
    (m.atBeta β).alpha = m.alpha ∧
    (m.atBeta β).C^2 = β*m.C^2 ∧
    ∀ i j, (m.atBeta β).d.shape i j = β * m.d.shape i j := by
  have hs : (m.atBeta β).C^2 = β*m.C^2 := by
    change (Real.sqrt β*m.C)^2 = _
    rw [mul_pow,Real.sq_sqrt hb.le]
  refine ⟨?_,?_,hs,?_⟩
  · simp only [hopping,atBeta,Well.scale]; ring
  · rw [alpha,hs,alpha]
    change β*m.C^2/(2*(β*m.w)) = _
    rw [mul_left_comm (2:ℝ) β, mul_div_mul_left _ _ hb.ne']
  · intro i j
    simp only [Well.shape,atBeta,Well.scale]
    ring

theorem reference_bound (hm : m.Proper) (hc : m.C = strong m.b) :
    ∀ᶠ β in 𝓝[≥] (1:ℝ),
      (m.reference.atBeta β).C^2 / (1-(m.reference.atBeta β).w) ≤
        strong m.b^2 / (1-m.w) := by
  have hw := hm.low
  have h₁ : 0 < 1 - m.w := by linarith [hm.high]
  have h₂ : 0 < 1 - (1:ℝ)*(m.w/2) := by linarith
  have hp := pow_pos (strong_pos m.blocks) 2
  let f (t : ℝ) := t * strong m.b^2 / (1-t*(m.w/2))
  have hf : ContinuousAt f 1 := by
    unfold f
    fun_prop (disch:=linarith)
  have he : f 1 < strong m.b^2 / (1-m.w) := by
    unfold f
    rw [one_mul,one_mul]
    exact div_lt_div_of_pos_left hp h₁ (by linarith)
  filter_upwards [hf.continuousWithinAt.eventually (gt_mem_nhds he),
    self_mem_nhdsWithin] with β hβ h
  rw [(beta_parameters m.reference (zero_lt_one.trans_le (show 1 ≤ β from h))).2.2.1]
  simpa only [reference,atBeta,hc,f] using hβ.le

end Matter

end Clock

end Phase
end Ohmic
