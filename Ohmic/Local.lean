module

public import Ohmic.Scalars
public import Ohmic.Gap
public import Ohmic.Moments
public import Ohmic.Bath

/-! Independent identical local Ohmic reservoirs. Units are set by the exponential cutoff. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℝ}

def spectrum : Measure ℝ := Bath.ohmic (1/2) 1

instance : IsFiniteMeasure spectrum := Bath.ohmicFinite (by norm_num) (by norm_num)

theorem spectrum_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂spectrum = ∫ x in Ioi 0, decay 0 x * f x := by
  rw [spectrum,Bath.ohmic, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num [decay]

def medium (V : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) : Reservoir (V × ℝ) where
  μ := ENNReal.ofReal p • (Measure.count.prod spectrum)
  finite := by
    rw [isFiniteMeasure_iff, smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  ω i := if 0 < i.2 then i.2 else 1
  meas := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    measurable_snd measurable_const
  pos i := by split <;> first | assumption | norm_num

abbrev Label (V : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) := Cloud (medium V p)
abbrev Packet (V : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) := Vec (Label V p)

def charge (r : V → ℝ) : Source (V × ℝ) :=
  ⟨fun i => r i.1,(BM.finite r).comp measurable_fst⟩

theorem medium_integral (hp : 0 ≤ p) {f : V × ℝ → ℝ} (hf : BM f) :
    ∫ i, f i ∂(medium V p).μ = p * ∑ j, ∫ x in Ioi 0, decay 0 x * f (j,x) := by
  simp only [medium, integral_smul_measure, ENNReal.toReal_ofReal hp,smul_eq_mul]
  rw [integral_prod _ (hf.int _), integral_count]
  simp_rw [spectrum_integral]

omit [MeasurableSingletonClass V] in
theorem freq_eq {x : ℝ} (hx : 0 < x) (j : V) : (medium V p).ω (j,x) = x := by
  simp [medium,hx]

def link (r u v : V → ℝ) := ∑ j, (r j - u j) * (r j - v j)

omit [MeasurableSingletonClass V] [MeasurableSpace V] in
theorem link_sym (r u : V → ℝ) : link r u u = link u r r := by
  unfold link
  apply Finset.sum_congr rfl
  intro _ _
  ring

variable (D : Band (medium V p))

theorem Band.pinned_corr (hp : 0 ≤ p) {s : ℝ} (hs : 0 ≤ s) (r u v : V → ℝ)
    (f g : Label V p) :
    D.corr (charge r) s (D.pin (charge u) f) (D.pin (charge v) g) =
      p * link r u v * R D.d s := by
  rw [Band.corr, medium_integral hp (D.corrBM _ hs _ _),mul_assoc,link,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R, ← integral_const_mul]
  conv_rhs => rw [← integral_Ici_eq_integral_Ioi]
  let h := fun x : ℝ => (r j-u j)*(r j-v j)*(decay s x / x)
  have he : Ioi 0 ∩ Ici D.d = Ici D.d :=
    inter_eq_self_of_subset_right (fun _ hx => D.pos.trans_le hx)
  change _ = ∫ x in Ici D.d, h x
  rw [show (∫ x in Ici D.d, h x) =
    ∫ x in Ioi 0, (Ici D.d).indicator h x from by rw [setIntegral_indicator measurableSet_Ici,he]]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' := freq_eq (p := p) (mem_Ioi.mp hx) j
  have hd : decay s x = decay 0 x * Real.exp (-(s*x)) := by
    rw [decay,decay,← Real.exp_add]; congr 1; ring
  simp only [Band.high,Band.pin,Band.dec,shifted,Band.mask,hx',charge,indicator,h,
    mem_Ici,hd]
  split <;> ring

theorem Band.pinned_amp (hp : 0 ≤ p) (r u : V → ℝ) (hl : link r u u = 2)
    (f : Label V p) : D.amp (charge r) (D.pin (charge u) f) = q p D.d := by
  have h := D.pinned_corr hp le_rfl r u u f f
  rw [Band.corr_zero,hl] at h
  rw [Band.amp,h,q]
  congr 1
  ring

theorem Band.proj_overlap (hp : 0 ≤ p) (r u : V → ℝ) (hl : link r u u = 2)
    (v w : Packet V p) :
    br innerK (D.proj (charge r) v) (D.proj (charge u) w) =
      q p D.d * br innerK (D.rest (charge r) v) (D.rest (charge u) w) := by
  rw [Band.proj,Band.proj,Band.rest,Band.rest,br_send,br_send',br_send,br_send',← br_mul]
  congr 1
  funext f g
  rw [D.pin_inner (charge r),D.pinned_amp hp r u hl,Band.low_pin]
  ring

def transition (p d k s : ℝ) := (q p d)^2 * (Real.exp (p*k*R d s) - 1)

theorem Band.proj_q (hp : 0 ≤ p) {s : ℝ} (hs : 0 ≤ s) (r u v : V → ℝ)
    (hu : link r u u = 2) (hv : link r v v = 2) (w z : Packet V p) :
    br (D.qK (charge r) s) (D.proj (charge u) w) (D.proj (charge v) z) =
      transition p D.d (link r u v) s *
        br innerK (D.rest (charge u) w) (D.rest (charge v) z) := by
  rw [Band.proj,Band.proj,Band.rest,Band.rest,br_send,br_send',br_send,br_send',← br_mul]
  congr 1
  funext f g
  rw [Band.qK,Band.base,D.pinned_amp hp r u hu,D.pinned_amp hp r v hv,
    Band.low_pin,Band.low_pin,D.pinned_corr hp hs,transition]
  ring

end Fock
end Ohmic
