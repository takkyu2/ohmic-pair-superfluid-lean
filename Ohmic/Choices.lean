module

public import Ohmic.Coarse

/-! Existence of a fixed microscopic Hamiltonian and all large-mesh estimates. -/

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

namespace Scheme

/-- Mesh-independent scalar choices. The extra estimate with a prescribed q
will be used for open single currents and relative winding. -/
def works {m : Matter} (c : Scheme m) (q : ℝ) :=
  2*c.ε ≤ q*(1-c.ε) ∧ 4^6 * c.r ≤ c.ε * LocalSum.budget ∧
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, c.Fine k n

theorem choose_base {q : ℝ} (hq : 0 < q) :
    ∃ m : Matter, ∃ c : Scheme m, c.works q ∧ m.C = strong m.b ∧ c.W = m.w := by
  obtain ⟨s₀⟩ := Scale.exists_scale
  obtain ⟨ε,hε,hε',hq',hs₀,r,hr,hr',hgap⟩ := small_coins s₀ hq
  obtain ⟨z,hz,hz',hfit⟩ := tolerance s₀.temp hr (ceiling s₀.t)
  obtain ⟨s,ht,hs,L,hL,hL',hmass,hfloor⟩ :=
    select_chain s₀ (sub_lt_self (Real.exp (4*s₀.t)) hz)
  rw [← ht] at hfit hmass
  rw [← hs] at hs₀
  obtain ⟨v⟩ := rates_exist s.temp hz
  have he : 0 < Real.exp (4*s.t)+z - Real.exp (4*v.u^2/v.θ) := sub_pos.mpr v.cool
  obtain ⟨N,hN,hlarge⟩ := (((tail_limit (ceiling s.t)).eventually (gt_mem_nhds he)).and
    (wrapped_high s.temp s.aux hL (capacity_pos v.jp v.vp v.high))).exists
  obtain ⟨δ,hδ,hlow⟩ := wrapped_low s.temp s.aux hL hL' N
  obtain ⟨K,hK⟩ := (choose_coarse v hz hr hδ).exists
  obtain ⟨b,hb⟩ := hK.exists
  obtain ⟨d,hd⟩ := Well.window_exists v.vp v.vu v.retains (holeRange (2*K+1))
  let m : Matter := ⟨b,hb.pos,v.J,v.w,d,strong b⟩
  let c : Scheme m :=
    ⟨s,N,K,v.a,v.high,v.v,L,v.u,ceiling s.t,r,1-z,v.θ,ε,v.w⟩

  have hf : c.Fixed := by
    refine ⟨v.ju,hb.many,hd,fun k => ⟨⟨v.α,v.f,zero_lt_one.trans v.cheap,
      (zero_lt_one.trans v.cheap).trans_le v.order,v.budget,rfl,rfl⟩⟩,le_rfl,le_rfl,hε,hε',?_,hs₀⟩
    change (2:ℝ)^6*r ≤ ε*LocalSum.budget
    linarith
  refine ⟨m,c,⟨hq',hgap,?_⟩,rfl,rfl⟩
  filter_upwards [hlow] with k hk
  filter_upwards [eventually_gt_atTop 0,hb.warm,hb.limit,enough_all hb.pos k] with n hn hw heff hen
  have hw' : Warm b n (4*v.J) (ceiling s.t) v.w (instant (bins b) n) :=
    { hw with j := by linarith [v.jp], room := by linarith [v.ju,hw.room] }
  have hv : (c.rule k).Valid b n :=
    ⟨s.temp,s.aux,hL,v.jp,v.vp,v.vu.le,v.ordered,
      pool_ready hw' v.wu v.vp.le v.vu.le (a:=v.a) (f:=v.high) (by linarith [v.ap])
        (by linarith [v.ap,v.ordered]) s.temp heff hb.mass hk (hlarge k) hen⟩
  refine ⟨hf,hn,hv,hw,v.wu,v.ju.le,hr,hr',v.lo,hb.upper,v.θle,
    sub_nonneg.mpr hz'.le,sub_le_self _ hz.le,hb.defect,?_,hfloor⟩
  refine ⟨_,_,_,hmass,?_,hb.collision,hfit⟩
  exact (lt_sub_iff_add_lt'.mp hN).le

theorem choose_scheme {q : ℝ} (hq : 0 < q) :
    ∃ m : Matter, ∃ c : Scheme m, c.works q := by
  obtain ⟨m,c,h,-⟩ := choose_base hq
  exact ⟨m,c,h⟩

variable {m : Matter} {c : Scheme m} {q : ℝ} (h : c.works q)
include h

theorem works.fixed : c.Fixed := by
  obtain ⟨k,hk⟩ := h.2.2.exists
  obtain ⟨_,hn⟩ := hk.exists
  exact hn.fixed

theorem works.proper : m.Proper := by
  obtain ⟨k,hk⟩ := h.2.2.exists
  obtain ⟨_,hn⟩ := hk.exists
  exact hn.proper

end Scheme

end Clock

end Phase
end Ohmic
