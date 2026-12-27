module

public import Ohmic.ReflectBounds

/-! Reflection controls the one-particle growth rate without a spectral gap. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Reflection

open Classical

open Net Flow Laplace Spin

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω} {J : V → V → ℝ} {t z : ℝ}

variable (r : V → Source Ω)

theorem growth_pos (he : (twin r J).bottom b t 0 ≤ 0) (s : NNReal) :
    0 < growth r J b t s := by
  unfold growth
  linarith [mul_nonpos_of_nonneg_of_nonpos (τ_nn s) he,
    mul_nonneg (sq_nonneg (τ s*t)) (residual_nn r J)]

theorem reflect_rate (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t)
    (he : (twin r J).bottom b t 0 ≤ 0) {s : NNReal}
    (hs : τ s*t*Spin.scale (pairNet J).B + (τ s*t)^2*residual r J ≤ 1) (v : Family V b) (i : V) (f : Cloud b) :
    Rate ((solo r J).step b t 0 s) (Real.sqrt (growth r J b t s)) v (node i f) := by
  let u : Family (V × V) b := node (i,i) (vacuum _)
  let K := size v * (Real.exp (cov f f) * (size (traceVec V b) + size u))
  have hn : 0 ≤ K := mul_nonneg (size_nn v) (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (size_nn _) (size_nn _)))
  have hg := growth_pos r he s
  refine ⟨Real.sqrt K,fun n => ?_⟩
  have hm := (step_sym (wide_control r h t s) t 0 s).elements (wide_nn r h ht hs) hg
    (growth_bound r h ht he s) (traceVec V b) u n
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hn,← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hg.le]
  refine (ip_cs ..).trans ?_
  simp only [K,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((diagonal_bound r J t s n i f).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (Real.exp_pos _).le)) (size_nn v)

theorem infinitesimal [Nonempty V] (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t)
    (he : (twin r J).bottom b t 0 ≤ 0) :
    (twin r J).bottom b t 0 / 2 ≤ (solo r J).bottom b t 0 := by
  let E := (twin r J).bottom b t 0
  have hc := τ_tendsto.mul_const t
  have hd := (hc.mul_const (Spin.scale (pairNet J).B)).add ((hc.pow 2).mul_const (residual r J))
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hd
  apply Spin.bottom_ge
  intro v
  have hx := ((tendsto_const_nhds (x := E/2)).sub
    (τ_tendsto.mul_const (t^2*residual r J/2))).mul_const (size v)
  rw [zero_mul,sub_zero] at hx
  have hy := tendsto_const_nhds (x := (solo r J).fieldEnergy v + 0*(solo r J).penalty v)
    (f := 𝓝[>] (0:NNReal))
  apply le_of_tendsto_of_tendsto hx
    (hy.sub ((((solo_control r h).kin_limit (le_refl 0) v).mono_left nhdsWithin_le_nhds).const_mul t))
  filter_upwards [hd.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with s hs hs'
  apply le_of_mul_le_mul_left _ (τ_pos (show 0 < s from hs'))
  have hg := growth_pos r he s
  have hb := rate_bound (step_sym (solo_control r h) t 0 s) (Real.sqrt_pos.mpr hg)
    (fun i j f g => reflect_rate r h ht he (le_of_lt hs) (node i f) j g) v
  have hr := sq_nonneg (Real.sqrt (growth r J b t s) - 1)
  rw [sub_sq,Real.sq_sqrt hg.le] at hr
  rw [step_eq] at hb
  unfold growth at hr hb
  unfold E
  linarith only [mul_nonneg hr (size_nn v),hb,(solo_control r h).pre (le_refl 0) s v]

end Ohmic.Fock.Reflection
