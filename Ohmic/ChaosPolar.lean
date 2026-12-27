module

public import Ohmic.ChaosPower

/-! Inclusion-exclusion on switches extracts precisely the surjective terms of a product. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {ι Ω : Type} [Fintype ι]

def onOff (x : Bool) : ℝ := if x then 1 else 0

def signBit (x : Bool) : ℝ := if x then 1 else -1

def sign (s : ι → Bool) : ℝ := ∏ i, signBit (s i)

variable [DecidableEq ι]

theorem switched (e : ι → ι) (s : ι → Bool) :
    (∏ i, onOff (s (e i))) = ∏ j, if j ∈ Set.range e then onOff (s j) else 1 := by
  by_cases h : ∀ i, s (e i) = true
  · rw [prod_eq_one (fun i _ => show onOff (s (e i)) = 1 by rw [h]; rfl)]
    symm
    refine prod_eq_one fun j _ => ?_
    split
    · next hj =>
        obtain ⟨i,rfl⟩ := hj
        rw [h]
        rfl
    rfl
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz : onOff (s (e i)) = 0 := by simp [onOff,hi]
  rw [prod_eq_zero (mem_univ i) hz,prod_eq_zero (mem_univ (e i))
    (by rw [ite_eq_left (show e i ∈ Set.range e from ⟨i,rfl⟩),hz])]

theorem alternating (e : ι → ι) :
    (∑ s : ι → Bool, sign s * ∏ i, onOff (s (e i))) =
    if Function.Surjective e then 1 else 0 := by
  simp only [switched,sign,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : ι => Bool)
    (fun i u => signBit u * (if i ∈ Set.range e then onOff u else 1))]
  by_cases he : Function.Surjective e
  · rw [ite_eq_left he]
    refine prod_eq_one fun i _ => ?_
    have hi : i ∈ Set.range e := he i
    simp [hi, signBit,onOff]
  rw [ite_eq_right he]
  unfold Function.Surjective at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hm : i ∉ Set.range e := fun ⟨j,hj⟩ => hi j hj
  exact prod_eq_zero (mem_univ i) (by simp [hm,signBit])

def mix (s : ι → Bool) (F : ι → Ω → ℝ) (i : Ω) := ∑ j, onOff (s j) * F j i

theorem polar (F : ι → Ω → ℝ) (x : ι → Ω) :
    (∑ s : ι → Bool, sign s * ∏ i, mix s F (x i)) =
    ∑ e : ι → ι, if Function.Surjective e then ∏ i, F (e i) (x i) else 0 := by
  simp only [mix,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_mul_distrib,← mul_assoc,← sum_mul,alternating]
  split <;> simp

end Ohmic.Fock.Chaos
