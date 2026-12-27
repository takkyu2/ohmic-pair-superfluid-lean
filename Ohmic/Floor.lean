module

public import Ohmic.Response

/-! Uniform lower floor of the thinned transform as the convolution parameters increase. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Bessel

variable {t r : ℝ}

def sumCore (t r : ℝ) := ∑' j, core t r j

theorem sumCore_limit (ht : 0 < t) :
    Tendsto (sumCore t) atTop (𝓝 (Real.exp (2*t))) := by
  rw [← (total ht).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (weight ht).sum (fun j => ?_) ?_
  · simpa only [core,one_pow,mul_one] using ((B_limit j).pow 2).const_mul (I t j)
  filter_upwards [eventually_gt_atTop 0] with r hr j
  rw [Real.norm_of_nonneg (core_pos ht hr j).le]
  exact core_bound ht hr _

theorem core_floor {X : Type} [AddCommGroup X] [Fintype X]
    (ht : 0 < t) (hr : 0 < r) (χ : Ch X) (x : X) :
    Real.exp (-(2*t)) - (Real.exp (2*t) - sumCore t r) ≤ bond (core t r) χ x := by
  have hi := (bond_expansion (weight ht) (even t) χ).re x
  have hc := (bond_expansion (core_weight ht hr)
    (fun j => by simp [core,B,even] : Mirror (core t r)) χ).re x
  have h := (hi.sub hc).summable.tsum_le_tsum (fun i => by
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (core_bound ht hr i))
      (le_trans (le_abs_self _) (cs_abs _ _)))
    (((total ht).sub (core_weight ht hr).sum.hasSum).summable)
  rw [(hi.sub hc).tsum_eq,((total ht).sub (core_weight ht hr).sum.hasSum).tsum_eq,
    bond_cos ht] at h
  have hh := Real.exp_le_exp.mpr (show -(2*t) ≤ 2*t*cs χ x by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (cs_abs χ x)).1 ht.le])
  unfold sumCore
  linarith

theorem floor_near (ht : 0 < t) {Z : ℝ} (hz : Z < Real.exp (4*t)) :
    ∀ᶠ L : ℝ in 𝓝[<] (Real.exp (2*t)), 0 < L ∧ L < Real.exp (2*t) ∧
      ∀ᶠ r in atTop, Z ≤ L * sumCore t r ∧
        1 ≤ 2*(L * (Real.exp (-(2*t)) - (Real.exp (2*t) - sumCore t r))) := by
  have he : Real.exp (2*t)*Real.exp (2*t) = Real.exp (4*t) := by
    rw [← Real.exp_add]; ring_nf
  have hp : Real.exp (2*t) * Real.exp (-(2*t)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hd : Tendsto (fun L : ℝ => L) (𝓝[<] (Real.exp (2*t))) (𝓝 (Real.exp (2*t))) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hd.eventually (lt_mem_nhds (Real.exp_pos _)),
    (hd.mul_const (Real.exp (2*t))).eventually (lt_mem_nhds (hz.trans_eq he.symm)),
    (hd.mul_const (Real.exp (-(2*t)))).eventually (lt_mem_nhds
      (show 1/2 < _ by rw [hp]; norm_num))] with L hL hL' h₁ h₂
  refine ⟨hL',hL,?_⟩
  have h₃ := ((tendsto_const_nhds (x:=Real.exp (-(2*t)))).sub
    ((tendsto_const_nhds (x:=Real.exp (2*t))).sub (sumCore_limit ht))).const_mul L
  rw [sub_self,sub_zero] at h₃
  filter_upwards [((sumCore_limit ht).const_mul L).eventually (lt_mem_nhds h₁),
    h₃.eventually (lt_mem_nhds h₂)] with r hr hr'
  exact ⟨le_of_lt hr,by linarith⟩

end Bessel

end Phase
end Ohmic
