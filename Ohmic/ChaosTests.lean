module

public import Ohmic.ChaosCode

/-! Testing square-integrable functions against all real dilations of exponential vectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

open scoped InnerProductSpace

def times (t : ℝ) (f : Cloud b) : Cloud b where
  val i := t * f i
  bm := (BM.const t).mul f.bm
  reg := by
    simpa only [mul_left_comm t] using (BM.const t).mul f.reg

def sampleValue (f : Cloud b) (p : Sample Ω) :=
  √(weight b p.1 p.2) * (∏ j, one f (p.2 j)) / √(p.1.factorial:ℝ)

def adjust (f : Cloud b) := exp (-(cov f f)/2)

theorem lift_ket (f : Cloud b) (p : Sample Ω) :
    lift b (packet (ket f)) p = adjust f * sampleValue f p := by
  simp only [lift,packet,lin_atom,sampleValue,basis,adjust,scale]
  ring

theorem times_one (t : ℝ) (f : Cloud b) (i : Ω) : one (times t f) i = t * one f i := by
  simp only [one,times,mul_div_assoc]

theorem times_sample (t : ℝ) (f : Cloud b) (p : Sample Ω) :
    sampleValue (times t f) p = t ^ p.1 * sampleValue f p := by
  simp only [sampleValue,times_one,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

theorem product_int (g : Room b) (v : Vec (Cloud b)) :
    Integrable (fun p => g p * lift b (packet v) p) (joined b) := by
  have h := L2.integrable_inner (𝕜:=ℝ) (place b v) g
  apply h.congr
  filter_upwards [place_ae v] with p hp
  simp [hp, RCLike.inner_apply, mul_comm]

theorem product_eq (g : Room b) (v : Vec (Cloud b)) :
    (∫ p, g p * lift b (packet v) p ∂joined b) = ⟪place b v,g⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [place_ae v] with p hp
  simp [hp, RCLike.inner_apply, mul_comm]

theorem test_integrable (g : Room b) (f : Cloud b) :
    Integrable (fun p => g p * sampleValue f p) (joined b) := by
  have he : adjust f ≠ 0 := (exp_pos _).ne'
  have h := (product_int g (ket f)).const_mul (adjust f)⁻¹
  simp only [lift_ket,mul_left_comm (g _) (adjust f),inv_mul_cancel_left₀ he] at h
  exact h

end Ohmic.Fock.Chaos
