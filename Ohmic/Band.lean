module

public import Ohmic.Cloud

/-! High-band vacuum projection. Low modes are retained as vectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {Ω : Type} [MeasurableSpace Ω]

structure Band (b : Reservoir Ω) where
  d : ℝ
  pos : 0 < d

namespace Band

variable {b : Reservoir Ω} (D : Band b) (r : Source Ω)

def mask (i : Ω) : ℝ := if D.d ≤ b.ω i then 1 else 0

theorem maskBM : BM D.mask :=
  BM.ite (p := fun i => D.d ≤ b.ω i) (measurableSet_le measurable_const b.meas)
    (BM.const _) (BM.const _)

theorem mask_reg : BM (fun i => (b.ω i)⁻¹ * D.mask i) := by
  refine ⟨b.meas.inv.mul D.maskBM.meas, D.d⁻¹, (inv_pos.mpr D.pos).le, fun i => ?_⟩
  simp only [mask]
  split
  · rename_i hi
    rw [mul_one,abs_of_pos (inv_pos.mpr (b.pos i))]
    exact inv_anti₀ D.pos hi
  · simpa using (inv_pos.mpr D.pos).le

def low (f : Cloud b) : Cloud b where
  val i := (1 - D.mask i) * f i
  bm := ((BM.const _).sub D.maskBM).mul f.bm
  reg := by
    simpa only [mul_left_comm (1 - D.mask _)] using ((BM.const 1).sub D.maskBM).mul f.reg

def high (f : Cloud b) : Cloud b where
  val i := D.mask i * shifted r f i
  bm := D.maskBM.mul (shiftedBM ..)
  reg := by simpa only [mul_assoc] using D.mask_reg.mul (shiftedBM r f)

def pin (f : Cloud b) : Cloud b where
  val i := f i - D.high r f i
  bm := f.bm.sub (D.high r f).bm
  reg := by simpa only [mul_sub] using f.reg.sub (D.high r f).reg

def amp (f : Cloud b) := Real.exp (-(cov (D.high r f) (D.high r f))/2)

def base (f g : Cloud b) := innerK (D.low f) (D.low g) * (D.amp r f * D.amp r g)

def proj : Vec (Cloud b) →ₗ[ℝ] Vec (Cloud b) := send (D.pin r) (D.amp r)

def rest : Vec (Cloud b) →ₗ[ℝ] Vec (Cloud b) := send D.low (D.amp r)

def excited (v : Vec (Cloud b)) := v - D.proj r v

def highE (f g : Cloud b) :=
  (∫ i, D.high r f i * D.high r g i ∂b.μ) * innerK f g

theorem psd_base : PSD (D.base r) :=
  ((psd_inner b).pull D.low).mul (PSD.rank (D.amp r))

theorem psd_high : PSD (D.highE r) :=
  (PSD.integral (A := fun i f g => D.high r f i * D.high r g i)
    (.of_forall fun i => PSD.rank (fun f => D.high r f i))
    (fun f g => ((D.high r f).bm.mul (D.high r g).bm).int b.μ)).mul (psd_inner b)

theorem energy_le (v : Vec (Cloud b)) : br (D.highE r) v v ≤ br (energyK r) v v := by
  let t := fun (f : Cloud b) i => shifted r f i - D.high r f i
  have h : ∀ f, BM (t f) := fun f => (shiftedBM r f).sub (D.high r f).bm
  have e (f g : Cloud b) : energyK r f g - D.highE r f g =
      (∫ i, t f i * t g i ∂b.μ) * innerK f g := by
    rw [energyK,highE,← sub_mul,← integral_sub
      (((shiftedBM r f).mul (shiftedBM r g)).int _)
      (((D.high r f).bm.mul (D.high r g).bm).int _)]
    congr 1
    apply integral_congr_ae
    filter_upwards with i
    simp only [t,high,mask]
    split <;> simp
  apply PSD.br_le
  simp only [e]
  exact (PSD.integral (A := fun i f g => t f i * t g i)
    (.of_forall fun i => PSD.rank (fun f => t f i))
    (fun f g => ((h f).mul (h g)).int _)).mul (psd_inner b)

theorem split_inner (f g : Cloud b) :
    innerK f g = innerK (D.low f) (D.low g) * innerK (D.high r f) (D.high r g) := by
  simp only [inner_action,← Real.exp_add,← neg_add]
  congr 2
  rw [← integral_add ((actionBM ..).int _) ((actionBM ..).int _)]
  apply integral_congr_ae
  filter_upwards with i
  simp only [action,low,high,shifted,mask]
  split <;> ring

theorem reconstruct (f g : Cloud b) :
    innerK f g = D.base r f g * Real.exp (cov (D.high r f) (D.high r g)) := by
  rw [D.split_inner r,base,amp,amp,mul_assoc]
  congr 1
  simp only [innerK,← Real.exp_add,neg_div,sub_eq_add_neg]

@[simp] theorem low_pin (f : Cloud b) : D.low (D.pin r f) = D.low f := by
  apply Cloud.ext
  funext i
  simp only [low,pin,high,mask]
  split <;> simp

@[simp] theorem high_pin (f : Cloud b) : D.high r (D.pin r f) = vacuum b := by
  apply Cloud.ext
  funext i
  simp only [pin,high,shifted,mask,vacuum]
  split <;> ring

@[simp] theorem amp_pin (f : Cloud b) : D.amp r (D.pin r f) = 1 := by
  simp [amp]

theorem pin_inner (f g : Cloud b) :
    innerK (D.pin r f) g = innerK (D.low f) (D.low g) * D.amp r g := by
  rw [D.reconstruct r]
  simp [base]

theorem br_base (v w : Vec (Cloud b)) :
    br (D.base r) v w = br innerK (D.rest r v) (D.rest r w) := by
  rw [rest, br_send,br_send']
  congr 1
  funext f g
  unfold base
  ring

theorem br_proj (v w : Vec (Cloud b)) :
    br innerK (D.proj r v) w = br (D.base r) v w := by
  rw [proj,br_send]
  congr 1
  funext f g
  rw [D.pin_inner r,base]
  ring

theorem br_proj' (v w : Vec (Cloud b)) :
    br innerK v (D.proj r w) = br (D.base r) v w := by
  rw [(psd_inner b).swap, br_proj, (D.psd_base r).swap]

theorem br_PP (v w : Vec (Cloud b)) :
    br innerK (D.proj r v) (D.proj r w) = br (D.base r) v w := by
  rw [br_proj,proj,br_send']
  congr 1
  funext f g
  simp [base]
  ring

theorem br_QQ (v w : Vec (Cloud b)) :
    br innerK (D.excited r v) (D.excited r w) = br innerK v w - br (D.base r) v w := by
  simp only [excited,br_sub,br_sub',br_proj',br_proj]
  have he := D.br_PP r v w
  rw [D.br_proj' r] at he
  rw [he]
  ring

end Band

end Fock
end Ohmic
