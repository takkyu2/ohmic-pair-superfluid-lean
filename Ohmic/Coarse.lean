module

public import Ohmic.Rates

/-! Choose the bin count and the strength of the bath before either fine mesh. -/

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

variable {t z T r δ w θ : ℝ} {K b : ℕ}

theorem inverse_bins :
    Tendsto (fun b => (bins b : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [cast_bins,inv_pow,Pi.inv_apply,zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2

theorem overlap_vanishes (K : ℕ) :
    Tendsto (fun b => (bins b:ℝ)*36*(K/(bins b:ℝ))^2) atTop (𝓝 0) := by
  have he := inverse_bins.const_mul (36*(K:ℝ)^2)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have : 0 < (bins b:ℝ) := by rw [cast_bins]; positivity
  field_simp

theorem upper_limit (K : ℕ) (w : ℝ) :
    Tendsto (fun b => (1-K/(bins b:ℝ))/(1+w)) atTop (𝓝 (1/(1+w))) := by
  simpa only [div_eq_mul_inv,mul_zero,sub_zero] using
    (((inverse_bins.const_mul (K:ℝ)).const_sub 1).div_const (1+w))

theorem spill_limit (T : ℝ) (K : ℕ) :
    Tendsto (fun b => spill T b K) atTop (𝓝 (envelope T/2^K)) := by
  simpa only [spill,div_eq_mul_inv,Pi.inv_apply,mul_zero,zero_add] using
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul
      (4*Real.exp (17*T^2)*envelope T)).add_const (envelope T/2^K))

structure Coarse (v : HeatChoice t z) (b K : ℕ) (r δ : ℝ) : Prop where
  pos : 0 < b
  wide : 32*ceiling t ≤ b
  many : K ≤ bins b
  collision : (bins b:ℝ)*36*(K/(bins b:ℝ))^2 ≤ z
  upper : v.θ ≤ (1-K/(bins b:ℝ))/(1+v.w)
  defect : spill (ceiling t) b K ≤ tiny (envelope (ceiling t)) r
  mass : bernoulliError (bins b) t + envelope (ceiling t) / 2^K ≤ δ
  limit : ∀ᶠ n in atTop, t ≤ effective b n (v.J*v.v^2) v.a

theorem choose_coarse (v : HeatChoice t z) (hz : 0 < z) (hr : 0 < r) (hd : 0 < δ) :
    ∀ᶠ K in atTop, ∀ᶠ b in atTop, Coarse v b K r δ := by
  have hm : 0 < tiny (envelope (ceiling t)) r :=
    tiny_pos (Real.one_le_exp (by positivity)) hr
  filter_upwards [(tail_limit (ceiling t)).eventually (gt_mem_nhds hm),
    (tail_limit (ceiling t)).eventually (gt_mem_nhds hd)] with K hk he
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (32*ceiling t)),
    eventually_ge_atTop K,(overlap_vanishes K).eventually (gt_mem_nhds hz),
    (upper_limit K v.w).eventually (lt_mem_nhds v.hi),
    (spill_limit (ceiling t) K).eventually (gt_mem_nhds hk),
    (error_limit t).eventually (gt_mem_nhds (sub_pos.mpr he)),
    effective_event (a:=v.a) (zero_lt_one.trans_le v.ap) v.hot]
    with b hb hbig hmany hc hu hs hδ hl
  exact ⟨hb,hbig,hmany.trans (Nat.le_self_pow (by decide) _),hc.le,hu.le,hs.le,
    (lt_sub_iff_add_lt.mp hδ).le,hl⟩

theorem Coarse.warm {v : HeatChoice t z} (h : Coarse v b K r δ) :
    ∀ᶠ n in atTop, Warm b n (4*v.u) (ceiling t) v.w (instant (bins b) n) := by
  have hb : 0 < bins b := pow_pos h.pos _
  filter_upwards [eventually_fine (strength b) (by exact_mod_cast hb : 0 < (bins b:ℝ))]
    with n hn
  exact ⟨⟨h.pos,ceiling_pos _,h.wide,hn⟩,by linarith [v.jp,v.ju],v.warm,v.wp,
    by linarith [v.wu],instant_time hb _⟩

end Clock

end Phase
end Ohmic
