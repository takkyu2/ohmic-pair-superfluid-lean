module

public import Ohmic.UpperError

/-! A modulus of convergence independent of the number of configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

def kappa (p : ℝ) := (1 + p⁻¹)/2

def cut (p t : ℝ) := t ^ kappa p

def modulus (p K M η u t : ℝ) :=
  leftError p K η t (cut p t) + rightError p K M t u

theorem kappa_range (hp : 1 < p) :
    0 < kappa p ∧ 0 < 1 - kappa p ∧ 0 < kappa p * p - 1 := by
  have hp0 : 0 < p := by linarith
  unfold kappa
  have he := inv_lt_one_of_one_lt₀ hp
  refine ⟨by positivity, by linarith, ?_⟩
  field_simp
  linarith

theorem pow_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
  simpa only [Real.zero_rpow ha.ne'] using
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) h.tendsto)

theorem cut_limit (hp : 1 < p) :
    Tendsto (cut p) (𝓝[>] 0) (𝓝 0) := pow_limit (kappa_range hp).1

theorem spare_limit (hp : 1 < p) (K : ℝ) :
    Tendsto (fun t => spare K t (cut p t)) (𝓝[>] 0) (𝓝 1) := by
  have hm := ((pow_limit (kappa_range hp).2.1).mul_const K).const_sub 1
  rw [zero_mul,sub_zero] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_sub (mem_Ioi.mp ht),Real.rpow_one,spare,cut]
  ring

theorem q_limit (hp : 1 < p) :
    Tendsto (fun t => q p (cut p t)/t) (𝓝[>] 0) (𝓝 0) := by
  have hl := (pow_limit (kappa_range hp).2.2).const_mul ((3:ℝ)^p)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (q_pos ..).le (mem_Ioi.mp ht).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' := mem_Ioi.mp ht
    have hc : 0 < cut p t := Real.rpow_pos_of_pos ht' _
    refine (div_le_div_of_nonneg_right (q_le (by linarith : 0 ≤ p) hc) ht'.le).trans_eq ?_
    rw [Real.rpow_sub ht',Real.rpow_one,Real.mul_rpow (by norm_num) hc.le,
      Real.rpow_mul ht'.le,cut,mul_div_assoc]

theorem scale_limit : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem left_limit (hp : 1 < p) (K η : ℝ) :
    Tendsto (fun t => leftError p K η t (cut p t)) (𝓝[>] 0) (𝓝 0) := by
  have hq : Tendsto (fun t => q p (cut p t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (q_limit hp).mul scale_limit
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (mem_Ioi.mp ht).ne'
  have hf : Tendsto (fun t => prefactor p K t (cut p t)) (𝓝[>] 0) (𝓝 (2*p-1)) := by
    simpa [prefactor] using! (tendsto_const_nhds (x := 2*p-1)).div
      (spare_limit hp K) one_ne_zero
  have hs : Tendsto (fun t => sharp (2*p) (cut p t)) (𝓝[>] 0) (𝓝 (1/(2*p-1))) := by
    simpa [sharp] using ((cut_limit hp).const_mul (2*p*(2*p+1))
      |>.div_const ((2*p-1)*(2*p-2)) |>.const_add (1/(2*p-1)))
  have h1 := ((q_limit hp).const_mul (2*p-1)).mul_const K
  have h2 := ((hf.mul hs).sub_const 1).mul_const (K^2)
  have h3 := (hf.mul ((hq.const_mul η).mul_const (crude p))).mul_const (K^2)
  have h0 : 2*p-1 ≠ 0 := by linarith
  simpa [leftError,h0] using (h1.add h2).add h3

theorem right_limit (p K M u : ℝ) :
    Tendsto (fun t => rightError p K M t u) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t => rightError p K M t u) := by unfold rightError A; fun_prop
  simpa [rightError,A] using
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (h.continuousAt (x := 0)).tendsto)

theorem modulus_limit (hp : 1 < p) (K M η u : ℝ) :
    Tendsto (modulus p K M η u) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_add] using! (left_limit hp K η).add (right_limit p K M u)

theorem uniform {u M η : ℝ} (hp : 1 < p) (hu : 0 ≤ u)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hη : 1 ≤ η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (V C : Type) [Fintype V] [Fintype C]
      [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty C] (T : Net V C),
      T.Regular K → T.Compatible η → (∀ j, T.D j ≤ M) → (∃ j, T.D j = 0) →
      |T.bottom p t (u*A p t)/A p t - T.effectiveEdge u| ≤ modulus p K M η u t := by
  filter_upwards [self_mem_nhdsWithin,(spare_limit hp K).eventually (lt_mem_nhds one_pos)]
    with t ht hs
  intro V C _ _ _ _ _ T hr hc hd hz
  have ht' := mem_Ioi.mp ht
  have hd' : 0 < cut p t := Real.rpow_pos_of_pos ht' _
  have ha : t*K < cut p t := (div_lt_one hd').mp (sub_pos.mp hs)
  have hl := master_lower ⟨cut p t,hd'⟩ hp hr hη hc ht' hu hK ha hz
  have hh := master_upper hr hp ht' hu hK hM hd hz
  have hn := left_nn hp hK ht'.le hη hd' ha
  have hnn : 0 ≤ rightError p K M t u := by
    have h0 : 0 < 2*p-1 := by linarith
    have h1 := A_pos hp ht'
    have h2 := J0_pos hp
    unfold rightError
    positivity
  change T.effectiveEdge u - leftError p K η t (cut p t) ≤ _ at hl
  rw [modulus,abs_le]
  constructor <;> linarith

end Net

end Fock
end Ohmic
