module

public import Ohmic.Heat

/-! The high spectral gap and an energy bound for a single heat difference. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

namespace Band

variable (D : Band b) (r : Source Ω)

def weighted (c : Ω → ℝ) (f g : Cloud b) :=
  ∫ i, c i * ((b.ω i)⁻¹ * D.high r f i * D.high r g i) ∂b.μ

def mass (f g : Cloud b) := ∫ i, D.high r f i * D.high r g i ∂b.μ

theorem control {a : ℝ} {c : Ω → ℝ} (he : BM c)
    (hd : ∀ i, D.d ≤ b.ω i → 1 - c i ≤ a * b.ω i) :
    PSD (fun f g => a * D.mass r f g - (D.corr r 0 f g - D.weighted r c f g)) := by
  let A := fun (i : Ω) (f g : Cloud b) => a * (D.high r f i * D.high r g i) -
    ((b.ω i)⁻¹ * D.high r f i * D.high r g i -
      c i * ((b.ω i)⁻¹ * D.high r f i * D.high r g i))
  have ha (i : Ω) : PSD (A i) := by
    by_cases hi : D.d ≤ b.ω i
    · have hc : 0 ≤ a - (1-c i)*(b.ω i)⁻¹ := by
        rw [sub_nonneg,← div_eq_mul_inv, div_le_iff₀ (b.pos i)]
        exact hd i hi
      convert (PSD.rank (fun f => D.high r f i)).scale hc using 1
      funext f g
      unfold A
      ring
    · simpa [A,high,mask,hi] using (PSD.zero (X := Cloud b))
  have h (f g : Cloud b) := (D.high r f).reg.mul (D.high r g).bm
  have h' (f g : Cloud b) := (D.high r f).bm.mul (D.high r g).bm
  have hA (f g : Cloud b) : BM (fun i => A i f g) :=
    ((BM.const a).mul (h' f g)).sub ((h f g).sub (he.mul (h f g)))
  convert PSD.integral (μ := b.μ) (.of_forall ha) (fun f g => (hA f g).int _) using 1
  funext f g
  simp only [A]
  rw [corr_zero, mass, cov, weighted, ← integral_const_mul,
    ← integral_sub ((h f g).int _) ((he.mul (h f g)).int _),
    ← integral_sub (((BM.const a).mul (h' f g)).int _)
      (((h f g).sub (he.mul (h f g))).int _)]

theorem control_exp {a : ℝ} {L : Ker (Cloud b)} (hL : PSD L)
    (hg : PSD (fun f g => D.corr r 0 f g - L f g))
    (hc : PSD (fun f g => a * D.mass r f g - (D.corr r 0 f g - L f g)))
    (v : Vec (Cloud b)) :
    br (fun f g => D.base r f g * (Real.exp (D.corr r 0 f g) - Real.exp (L f g))) v v
      ≤ a * br (D.highE r) v v := by
  rw [← br_mul]
  apply PSD.br_le
  convert (D.psd_base r).mul (hL.exp_bound hg hc) using 1
  funext f g
  rw [corr_zero,highE,D.reconstruct r,mass]
  ring

theorem gap (v : Vec (Cloud b)) :
    D.d * br innerK (D.excited r v) (D.excited r v) ≤ br (D.highE r) v v := by
  have hc := D.control r (a := D.d⁻¹) (BM.const 0) fun i hi => by
    rw [sub_zero, inv_mul_eq_div]
    exact (one_le_div D.pos).mpr hi
  have hw : D.weighted r (fun _ => 0) = fun _ _ => 0 := by
    funext f g; simp [weighted]
  rw [hw] at hc
  have h := D.control_exp r PSD.zero (by simpa only [sub_zero] using D.psd_corr r le_rfl) hc v
  rw [D.br_QQ r,← D.br_q_zero r, mul_comm,← le_div_iff₀ D.pos]
  simpa only [Real.exp_zero,inv_mul_eq_div] using! h

theorem step {ε : ℝ} (he : 0 ≤ ε) (v : Vec (Cloud b)) :
    br (D.qK r 0) v v - br (D.qK r ε) v v ≤ ε * br (D.highE r) v v := by
  have hc := D.control r (a := ε) (decBM b he) fun i _ => by
    unfold dec
    linarith [Real.add_one_le_exp (-(ε*b.ω i))]
  have h := D.control_exp r (D.psd_corr r he) (D.corr_mono r le_rfl he) hc v
  rw [← br_minus]
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext f g
  unfold qK
  ring

end Band

end Fock
end Ohmic
