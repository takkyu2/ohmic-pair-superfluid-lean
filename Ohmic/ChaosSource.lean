module

public import Ohmic.ChaosExchange

/-! Arbitrarily small relative form bound for any change of the source. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

def reflect (s r : Source Ω) (d : ℝ) : Source Ω :=
  ⟨fun i => r i + d⁻¹*(r i-s i),r.bm.add ((BM.const _).mul (r.bm.sub s.bm))⟩

theorem shifted_identity (s r : Source Ω) {d : ℝ} (hd : 0 < d) (f g : Cloud b) :
    d * energyK (reflect s r d) f g =
      (1+d) * energyK r f g +
        ((1+d⁻¹) * (∫ i, (s i-r i)^2 ∂b.μ)) * innerK f g - energyK s f g := by
  have hi (a : Source Ω) := ((shiftedBM a f).mul (shiftedBM a g)).int b.μ
  have hs := ((s.bm.sub r.bm).pow 2).int b.μ
  have hab : Integrable (fun i => (1+d)*(shifted r f i * shifted r g i) +
      (1+d⁻¹)*(s i-r i)^2) b.μ :=
    ((hi r).const_mul (1+d)).add (hs.const_mul (1+d⁻¹))
  unfold energyK
  rw [← mul_assoc,← mul_assoc,← add_mul,← sub_mul]
  congr 1
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi r).const_mul (1+d)) (hs.const_mul (1+d⁻¹)),
    ← integral_sub hab (hi s)]
  apply integral_congr_ae
  filter_upwards with i
  simp only [shifted,reflect]
  field_simp
  ring

theorem change_source (s r : Source Ω) {d : ℝ} (hd : 0 < d) (v : Vec (Cloud b)) :
    br (energyK s) v v ≤ (1+d)*br (energyK r) v v +
      ((1+d⁻¹)*(∫ i, (s i-r i)^2 ∂b.μ))*br innerK v v := by
  have h := ((psd_energy b (reflect s r d)).scale hd.le).nn v
  simp only [shifted_identity s r hd,br_minus,br_plus,br_mul] at h
  exact sub_nonneg.mp h

end Ohmic.Fock.Chaos
