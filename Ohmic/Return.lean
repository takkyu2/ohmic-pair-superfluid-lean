module

public import Ohmic.Translate
public import Ohmic.PowerLaw

/-! Uncut continuum trial for a one-hop excursion in a fixed background. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℝ}

namespace Return

variable (r u : V → ℝ)

def src := offset (charge r) (charge u)

def profile (p : ℝ) (s : NNReal) : Label V p where
  val i := ((Band.dec (medium V p) s i) - 1) * src r u i
  bm := ((Band.decBM _ (show 0 ≤ (s:ℝ) by positivity)).sub (BM.const _)).mul (src r u).bm
  reg := by
    let b := medium V p
    have h : BM (fun i => (b.ω i)⁻¹ * (Band.dec b s i - 1)) := by
      refine ⟨b.meas.inv.mul ((Band.decBM b (show 0 ≤ (s:ℝ) by positivity)).sub (BM.const _)).meas, s, (show 0 ≤ (s:ℝ) by positivity), fun i => ?_⟩
      have hp := b.pos i
      have hd := Real.add_one_le_exp (-((s:ℝ)*b.ω i))
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (show 0 ≤ (s:ℝ) by positivity) hp.le))
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp),Band.dec,abs_of_nonpos (sub_nonpos.mpr he),
        inv_mul_eq_div,div_le_iff₀ hp]
      linarith
    simpa only [mul_assoc] using h.mul (src r u).bm

def amp (p : ℝ) (s : NNReal) :=
  Real.exp (-(2*p*Real.log (1+s)) + cov (profile r u p s) (profile r u p s)/2)

def psi (p : ℝ) (s : NNReal) : Packet V p :=
  amp r u p s • ket (profile r u p s)

theorem decay_mul (x s t : ℝ) : decay (s+t) x =
    decay 0 x * (Real.exp (-(s*x)) * Real.exp (-(t*x))) := by
  simp only [decay,← Real.exp_add]
  congr 1
  ring

theorem decay_single (x s : ℝ) : decay s x = decay 0 x * Real.exp (-(s*x)) := by
  simp only [decay,← Real.exp_add]
  congr 1
  ring

theorem scalar_cov {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ x in Ioi 0, decay 0 x * ((Real.exp (-(s*x))-1)*(Real.exp (-(t*x))-1)) / x) =
    Real.log (1+s) + Real.log (1+t) - Real.log (1+(s+t)) := by
  rw [← loss_all hs,← loss_all ht,← loss_all (add_nonneg hs ht),loss,loss,loss,
    ← integral_add (loss_int le_rfl hs) (loss_int le_rfl ht),
    ← integral_sub (show Integrable (fun x => (decay 0 x - decay s x)/x +
      (decay 0 x - decay t x)/x) (volume.restrict (Ioi 0)) from
        (loss_int le_rfl hs).add (loss_int le_rfl ht))
      (loss_int le_rfl (add_nonneg hs ht))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [decay_mul,decay_single x s,decay_single x t]
  ring

theorem cov_eq (hp : 0 ≤ p) (hr : link r u u = 2) (s t : NNReal) :
    cov (profile r u p s) (profile r u p t) =
    2*p * (Real.log (1+s) + Real.log (1+t) - Real.log (1+((s:ℝ)+t))) := by
  let f := profile r u p s
  let g := profile r u p t
  rw [cov,medium_integral hp (f.reg.mul g.bm),mul_comm 2 p,← hr,mul_assoc,
    ← scalar_cov (show 0 ≤ (s:ℝ) by positivity) (show 0 ≤ (t:ℝ) by positivity),link,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' := freq_eq (p := p) (mem_Ioi.mp hx) j
  simp only [f,g,profile,Band.dec,hx',src,offset,charge]
  ring

theorem shifted_eq (hp : 0 ≤ p) (hr : link r u u = 2) (s t : NNReal) :
    (∫ i, shifted (src r u) (profile r u p s) i * shifted (src r u) (profile r u p t) i
      ∂(medium V p).μ) = 2*p / (1+((s:ℝ)+t)) := by
  let f := profile r u p s
  let g := profile r u p t
  have hs := add_nonneg (show 0 ≤ (s:ℝ) by positivity) (show 0 ≤ (t:ℝ) by positivity)
  have h : tail 0 ((s:ℝ)+t) = 1/(1+((s:ℝ)+t)) := by simp [tail_eq hs,decay]
  rw [medium_integral hp ((shiftedBM _ f).mul (shiftedBM _ g)),mul_comm 2 p,
    ← mul_one (p*2),mul_div_assoc,← h, ← hr,mul_assoc,link,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tail,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' := freq_eq (p := p) (mem_Ioi.mp hx) j
  simp only [f,g,shifted,profile,Band.dec,hx',src,offset,charge,decay_mul]
  ring

theorem vac_psi (p : ℝ) (s : NNReal) :
    br innerK (ket (vacuum _)) (psi r u p s) = weight (2*p) s := by
  rw [psi,br_smul',br_kk,amp,innerK,← Real.exp_add,weight]
  simp only [vac_cov]
  congr 1
  ring

theorem psi_inner (hp : 0 ≤ p) (hr : link r u u = 2) (s t : NNReal) :
    br innerK (psi r u p s) (psi r u p t) = weight (2*p) ((s:ℝ)+t) := by
  rw [psi,psi,br_smul,br_smul',br_kk,amp,amp,innerK,← Real.exp_add,← Real.exp_add,weight,
    cov_eq r u hp hr s t]
  congr 1
  ring

theorem psi_energy (hp : 0 ≤ p) (hr : link r u u = 2) (s t : NNReal) :
    br (energyK (src r u)) (psi r u p s) (psi r u p t) =
      2*p*weight (2*p+1) ((s:ℝ)+t) := by
  have hi := psi_inner r u hp hr s t
  have h1 := weight_step (2*p+1) (add_nonneg (show 0 ≤ (s:ℝ) by positivity) (show 0 ≤ (t:ℝ) by positivity))
  rw [add_sub_cancel_right] at h1
  rw [psi,psi,br_smul,br_smul',br_kk] at hi
  rw [psi,psi,br_smul,br_smul',br_kk,energyK,shifted_eq r u hp hr]
  calc
    _ = 2*p/(1+((s:ℝ)+t)) * weight (2*p) ((s:ℝ)+t) := by rw [← hi]; ring
    _ = _ := by rw [h1]; field_simp

end Return

end Fock
end Ohmic
