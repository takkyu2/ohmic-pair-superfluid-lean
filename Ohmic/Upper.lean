module

public import Ohmic.Dressed

/-! Removing both endpoints of the finite trial quadrature. -/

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

open Return

variable [MeasurableSpace V] [MeasurableSingletonClass V]
    {r : V → ℝ} {a : C → ℝ} (h : NNReal) (n : ℕ)

variable {t U : ℝ}

theorem numerator (hr : T.Regular K) (hp : 0 < p) (ht : 0 ≤ t) (hu : 0 ≤ U)
    (ha : T.BlockVector r a) (hn : ∀ i, 0 ≤ a i) (hs : 0 < scalarNorm a) :
    T.bottom p t U * scalarNorm a ≤
      U * T.scalarCost a - t^2 * I (2*p) h n * T.scalarHop a +
      t^2 * J (2*p) h n * (U*T.scalarCost (T.next a) - T.bottom p t U * T.scalarHop a) := by
  have hc : 0 ≤ T.scalarHop a := ha.square.symm ▸ scalarNorm_nn (T.next a)
  have hj : 0 ≤ J (2*p) h n := by
    unfold J rect weight
    positivity
  have hv : 0 < size (T.dressed r a p t h n) := by
    rw [dressed_total h n ha hr hp.le]
    positivity
  have h1 := T.relative_trial (hr.bounded p ht hu) r hv
  rw [dressed_total h n ha hr hp.le,dressed_cost h n ha hr hp.le] at h1
  have h2 := dressed_field h n ha hr hp t
  have h3 := mul_le_mul_of_nonneg_left (dressed_kin h n ha hr hn p t) ht
  linarith only [h1,h2,h3]

theorem bottom_nonpos (hr : T.Regular K) (hp : 0 < p) (ht : 0 ≤ t) (hu : 0 ≤ U)
    (hz : ∃ j, T.D j = 0) : T.bottom p t U ≤ 0 := by
  obtain ⟨j,hj⟩ := hz
  let y := fun i => if i = j then (1:ℝ) else 0
  have he : scalarNorm y = 1 := by simp [scalarNorm,y,ite_pow]
  have hd : T.scalarCost y = 0 := by simp [scalarCost,y,ite_pow,mul_ite,hj]
  have hy : T.BlockVector (T.r j) y := by
    intro i hi
    by_cases h : i = j
    · rw [h]
    · simp [y,h] at hi
  have hn : ∀ i, 0 ≤ y i := fun _ => by unfold y; split <;> norm_num
  have h0 := numerator 0 0 hr hp ht hu hy hn (by rw [he]; norm_num)
  simpa [I,J,rect,he,hd] using h0

theorem approximate (hr : T.Regular K) (hp : 1 < p) (ht : 0 ≤ t) (hu : 0 ≤ U)
    (hz : ∃ j, T.D j = 0)
    (ha : T.BlockVector r a) (hn : ∀ i, 0 ≤ a i) (hs : 0 < scalarNorm a) :
    T.bottom p t U * scalarNorm a ≤
      U * T.scalarCost a - t^2 * (1/(2*p-1)-first (2*p) (n*h)-h) * T.scalarHop a +
      t^2 * J0 (2*p) * (U*T.scalarCost (T.next a) - T.bottom p t U * T.scalarHop a) := by
  have hp0 : 0 < p := by linarith
  have hc : 0 ≤ T.scalarHop a := ha.square.symm ▸ scalarNorm_nn (T.next a)
  have h0 := bottom_nonpos hr hp0 ht hu hz
  refine (numerator h n hr hp0 ht hu ha hn hs).trans (add_le_add
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (I_lower (by linarith) h.2 n) (sq_nonneg _)) hc))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (J_bound (by linarith) h.2 n) (sq_nonneg _)) ?_))
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h0 hc).trans
    (mul_nonneg hu (scalar_nonneg hr _)))

theorem upper_block (hr : T.Regular K) (hp : 1 < p) (ht : 0 ≤ t) (hu : 0 ≤ U)
    (hz : ∃ j, T.D j = 0)
    (ha : T.BlockVector r a) (hn : ∀ i, 0 ≤ a i) (hs : 0 < scalarNorm a) :
    T.bottom p t U * (scalarNorm a + t^2 * J0 (2*p) * T.scalarHop a) ≤
      U * T.scalarCost a - A p t * T.scalarHop a +
      t^2 * J0 (2*p) * U * T.scalarCost (T.next a) := by
  let F := fun x : ℝ => U * T.scalarCost a - t^2 * (1/(2*p-1) - x) * T.scalarHop a +
    t^2 * J0 (2*p) * (U*T.scalarCost (T.next a) - T.bottom p t U * T.scalarHop a)
  have hf : Continuous F := by unfold F; fun_prop
  have hx (δ : ℝ) (hδ : 0 < δ) : T.bottom p t U * scalarNorm a ≤ F δ := by
    have h1 := (first_vanish (by linarith : 1 < 2*p)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
    have h2 : Tendsto (fun k : ℕ => first (2*p) (k*δ) + δ) atTop (𝓝 δ) := by
      simpa [Function.comp_def] using h1.add_const δ
    apply ge_of_tendsto (hf.continuousAt.tendsto.comp h2)
    refine .of_forall fun k => ?_
    simp only [Function.comp_apply,F,← sub_sub]
    exact approximate ⟨δ,hδ.le⟩ k hr hp ht hu hz ha hn hs
  have hl : T.bottom p t U * scalarNorm a ≤ F 0 :=
    ge_of_tendsto (hf.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (.of_forall fun k => hx _ (by positivity))
  unfold F at hl
  unfold A
  simp only [div_eq_mul_inv] at hl ⊢
  linarith

end Net

end Fock
end Ohmic
