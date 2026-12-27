module

public import Ohmic.Step

/-! Short-time comparison with the exact infinitesimal energy in the quadratic-form order. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

namespace Flow

variable (r : Source Ω) (s t : NNReal)

theorem exp_remainder {X : Type} {A : Ker X} (h : PSD A) :
    PSD (fun x y => Real.exp (A x y) - 1 - A x y) := by
  refine PSD.series (A := fun n x y => (↑(n+2).factorial : ℝ)⁻¹ * A x y ^ (n+2))
    (fun n => (h.pow _).scale (by positivity)) ?_
  intro x y
  have he := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp (A x y))
  rw [← Real.exp_eq_exp_ℝ] at he
  simpa [Finset.sum_range_succ,div_eq_inv_mul,sub_add_eq_sub_sub] using he

variable {e : ℝ}

theorem before (he : 0 ≤ e) (v : Vec (Cloud b)) :
    br innerK v v - br (L r s e) v v ≤ (s:ℝ) * (br (energyK r) v v + e * br innerK v v) := by
  have hK := W_psd r s e b he
  have h := PSD.exp_bound (K := W r s e) (H := fun f g => (s:ℝ) * M r e f g)
    PSD.zero (by simpa only [sub_zero] using hK)
    (by simpa only [sub_zero] using pre_psd r s e b)
  rw [← br_minus,← br_mul,← br_plus,← br_mul]
  apply PSD.br_le
  convert (L_psd r s e b).mul h using 1
  funext f g
  rw [Real.exp_zero]
  have he' := L_reconstruct r s e f g
  unfold M energyK
  rw [← he']
  ring

theorem after (he : 0 ≤ e) (v : Vec (Cloud b)) :
    ((s+s:NNReal):ℝ) * (br (energyK r) (D r s e v) (D r s e v) +
      e * br innerK (D r s e v) (D r s e v)) ≤
    br innerK v v - br innerK (D r s e v) (D r s e v) := by
  rw [DD_energy,DD,← br_minus,← br_mul]
  apply PSD.br_le
  have h := (exp_remainder (W_psd r (s+s) e b he)).add (post_psd r (s+s) e b)
  convert (L_psd r (s+s) e b).mul h using 1
  funext f g
  rw [← L_reconstruct r (s+s) e f g]
  ring

theorem contraction (he : 0 ≤ e) (v : Vec (Cloud b)) :
    br innerK (D r s e v) (D r s e v) ≤ br innerK v v := by
  have hp : 0 ≤ br (energyK r) (D r s e v) (D r s e v) +
      e * br innerK (D r s e v) (D r s e v) :=
    add_nonneg ((psd_energy b r).nn _) (mul_nonneg he ((psd_inner b).nn _))
  exact sub_nonneg.mp ((mul_nonneg (by positivity) hp).trans (after r s he v))

theorem near (he : 0 ≤ e) (v : Vec (Cloud b)) :
    br innerK (D r s e v - v) (D r s e v - v) ≤
      2 * s * (br (energyK r) v v + e * br innerK v v) := by
  rw [br_sub,br_sub',br_sub',D_left r s e v v,D_inner r s e v v]
  linarith only [contraction r s he v,before r s he v]

theorem near_zero (he : 0 ≤ e) (v : Vec (Cloud b)) :
    Tendsto (fun s => br innerK (D r s e v - v) (D r s e v - v)) (𝓝 0) (𝓝 0) := by
  have h := (NNReal.continuous_coe.continuousAt (x := 0)).tendsto
  have h1 := (h.const_mul 2).mul_const (br (energyK r) v v + e * br innerK v v)
  simp only [NNReal.coe_zero,mul_zero,zero_mul] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => (psd_inner _).nn _) (.of_forall fun s => near r s he v)

theorem br_limit {f g : ℝ} {w : Source Ω} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (v u : Vec (Cloud b)) :
    Tendsto (fun s => br innerK (D r s f v) (D w s g u)) (𝓝 0) (𝓝 (br innerK v u)) := by
  have h := psd_inner b
  have sq_limit {x y : NNReal → Vec (Cloud b)} (hx : Tendsto
      (fun s => br innerK (x s) (x s)) (𝓝 0) (𝓝 0)) {c : ℝ}
      (hy : ∀ s, br innerK (y s) (y s) ≤ c) :
      Tendsto (fun s => br innerK (x s) (y s)) (𝓝 0) (𝓝 0) := by
    have hl := (hx.mul_const c).sqrt
    rw [zero_mul,Real.sqrt_zero] at hl
    apply squeeze_zero_norm (fun s => ?_) hl
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((h.cs _ _).trans
      (mul_le_mul_of_nonneg_left (hy s) (h.nn _)))
  have h1 := sq_limit (x := fun s => D r s f v - v) (y := fun s => D w s g u)
    (near_zero r hf v) (fun s => contraction w s hg u)
  have h2 := sq_limit (x := fun s => D w s g u - u) (y := fun _ => v) (near_zero w hg u)
    (fun _ => le_rfl)
  have h3 := (h1.add h2).add_const (br innerK v u)
  rw [zero_add,zero_add] at h3
  apply h3.congr
  intro s
  rw [br_sub,br_sub,h.swap (D w s g u) v,h.swap u v]
  ring

end Flow

end Fock
end Ohmic
