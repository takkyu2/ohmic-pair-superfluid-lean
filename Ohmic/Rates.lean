module

public import Ohmic.Stretch

/-! Choose microscopic hopping, a strictly positive spectral cutoff and two admissible prices. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {t z u J : ℝ}

def ceiling (t : ℝ) := 10000 * (Real.sqrt t + 1)

theorem ceiling_pos (t : ℝ) : 0 < ceiling t := by unfold ceiling; positivity

theorem choose_rate (ht : 0 < t) (hz : 0 < z) :
    ∃ u : ℝ, 0 < u ∧ 12*42*(2*(4*u)) ≤ ceiling t ∧ Real.exp (4*u^2) < Real.exp (4*t)+z ∧
      ∃ J : ℝ, 0 < J ∧ J < u ∧ t < J^2 := by
  let j := Real.sqrt t
  have hj : 0 < j := Real.sqrt_pos.mpr ht
  have hj' : j^2 = t := Real.sq_sqrt ht.le
  have h : Continuous (fun v : ℝ => Real.exp (4*v^2)) := by fun_prop
  have h₁ : ∀ᶠ v in 𝓝[>] j, Real.exp (4*v^2) < Real.exp (4*t)+z :=
    h.continuousWithinAt.eventually (gt_mem_nhds (by simpa [hj'] using hz))
  have h₂ : ∀ᶠ v in 𝓝[>] j, v < j+1 :=
    (gt_mem_nhds (by linarith : j < j+1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and (h₁.and h₂)).exists
  change j < u at hu
  obtain ⟨J,hJ,hJ'⟩ := exists_between hu
  refine ⟨u,hj.trans hu,?_,h₃,J,hj.trans hJ,hJ',?_⟩
  · change _ ≤ 10000*(j+1)
    linarith
  rw [← hj']
  exact pow_lt_pow_left₀ hJ hj.le (by decide)

structure HeatChoice (t z : ℝ) where
  u : ℝ
  J : ℝ
  v : ℝ
  w : ℝ
  α : ℝ
  f : ℝ
  θ : ℝ
  jp : 0 < J
  ju : J < u
  warm : 12*42*(2*(4*u)) ≤ ceiling t
  vp : 0 < v
  vu : v < 1
  retains : 1-z < v^2
  wp : 0 < w
  wu : w ≤ 1/2
  cheap : 1 < α
  order : α ≤ f
  budget : α⁻¹ + 6*f⁻¹ ≤ 1
  lo : 3/4 ≤ θ
  hi : θ < 1/(1+w)
  hot : t < (J*v^2)^2 / (α/(1-w))
  cool : Real.exp (4*u^2/θ) < Real.exp (4*t)+z

theorem rates_exist (ht : 0 < t) (hz : 0 < z) : Nonempty (HeatChoice t z) := by
  obtain ⟨u,hu,hw,hc,J,hj,hju,hh⟩ := choose_rate ht hz
  have ht₁ : ContinuousAt (fun w : ℝ => (J*(1-w)^2)^2/((1+w)/(1-w))) 0 := by
    fun_prop (disch:=norm_num)
  have ht₂ : ContinuousAt (fun w : ℝ => Real.exp (4*u^2/(1-2*w))) 0 := by
    fun_prop (disch:=norm_num)
  have he₁ : ∀ᶠ w in 𝓝[>] (0:ℝ), t < (J*(1-w)^2)^2/((1+w)/(1-w)) :=
    ht₁.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hh))
  have he₂ : ∀ᶠ w in 𝓝[>] (0:ℝ), Real.exp (4*u^2/(1-2*w)) < Real.exp (4*t)+z :=
    ht₂.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hc))
  have he₃ : ∀ᶠ w in 𝓝[>] (0:ℝ), w < min (1/8) (z/2) :=
    (gt_mem_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,h₀,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and
    (he₁.and (he₂.and he₃))).exists
  change 0 < w at h₀
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  refine ⟨⟨u,J,1-w,w,1+w,6*(1+w)/w,1-2*w,hj,hju,hw,by linarith,by linarith,
    by nlinarith,h₀,by linarith,by linarith,?_,?_,by linarith,?_,h₁,h₂⟩⟩
  · rw [le_div_iff₀ h₀]
    nlinarith
  · apply le_of_eq
    field_simp
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

namespace HeatChoice

variable (v : HeatChoice t z)

def a := v.α/(1-v.w)
def high := v.f/(1-v.w)

theorem ap : 1 ≤ v.a := by
  have hw := v.wu
  rw [a,le_div_iff₀ (by linarith)]
  linarith [v.cheap,v.wp]

theorem ordered : v.a ≤ v.high :=
  div_le_div_of_nonneg_right v.order (by linarith [v.wu])

theorem θle : v.θ ≤ v.a := by
  have := v.wp
  exact v.hi.le.trans (((div_le_one (by positivity)).mpr (by linarith)).trans v.ap)

end HeatChoice

end Clock

end Phase
end Ohmic
