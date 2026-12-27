module

public import Ohmic.Scheme

/-! The angular chain may be lengthened in coupling after fixing the vacancy odds. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor Bessel

variable {t w l L Z T r q : ℝ}

theorem extend_scale (s : Scale) (hl : s.l ≤ l) :
    ∃ u : Scale, u.t = s.t ∧ u.r = s.r ∧ u.l = l := by
  obtain ⟨ht,hr,ha,hb⟩ := s.ok
  have hn : 0 ≤ 1-1/s.t := by
    by_contra! h
    exact not_lt.mpr (hb.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)))) (by positivity)
  have he : (1-1/s.l)^2 ≤ (1-1/l)^2 := by
    refine pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one s.aux).mpr hr)) ?_ _
    exact sub_le_sub_left (one_div_le_one_div_of_le s.aux hl) _
  refine ⟨{ s with l := l, ok := ⟨ht,hr.trans hl,ha,?_⟩ },rfl,rfl,rfl⟩
  exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hn) (sq_nonneg _))

theorem select_chain (s : Scale) (hz : Z < Real.exp (4*s.t)) :
    ∃ u : Scale, u.t = s.t ∧ u.r = s.r ∧ ∃ L : ℝ, 0 < L ∧ L < Real.exp (2*u.t) ∧
      Z ≤ L * sumCore u.t u.l ∧
      1 ≤ 2*(L * (Real.exp (-(2*u.t)) - (Real.exp (2*u.t) - sumCore u.t u.l))) := by
  obtain ⟨L,h₁,h₂,h₃⟩ := (floor_near s.temp hz).exists
  obtain ⟨l,hl,h⟩ := ((eventually_ge_atTop s.l).and h₃).exists
  obtain ⟨u,ht,hr,he⟩ := extend_scale s hl
  refine ⟨u,ht,hr,L,h₁,?_⟩
  rw [ht,he]
  exact ⟨h₂,h⟩

theorem small_coins (s : Scale) (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 2*ε ≤ q*(1-ε) ∧ 2*ε ≤ s.r^6*(1-ε) ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 4^6*r ≤ ε * LocalSum.budget := by
  let ε := min (1/2:ℝ) (min (q/4) (s.r^6/4))
  have hp := s.pos
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1/2 := min_le_left _ _
  have h₂ : ε ≤ q/4 := (min_le_right ..).trans (min_le_left ..)
  have h₃ : ε ≤ s.r^6/4 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ε,he,by linarith,?_,?_,ε/4194304,by positivity,by linarith,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₁ hq.le]
  · linarith [mul_le_mul_of_nonneg_left h₁ (pow_nonneg hp.le 6)]
  unfold LocalSum.budget
  linarith

theorem tolerance (ht : 0 < t) (hr : 0 < r) (T : ℝ) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧
      fits (envelope T) (tiny (envelope T) r) (Real.exp (4*t)-z) (Real.exp (4*t)+z) (1-z) z := by
  have hm : 1 ≤ envelope T := Real.one_le_exp (by positivity)
  have hz : 1 < Real.exp (4*t) := Real.one_lt_exp_iff.mpr (by positivity)
  have hh : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and (hh.and
    ((fits_near hm (tiny_pos hm hr) hz).filter_mono nhdsWithin_le_nhds))).exists

end Clock

end Phase
end Ohmic
