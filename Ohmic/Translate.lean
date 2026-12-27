module

public import Ohmic.Kinetic

/-! Constant charge offsets by a sequence of infrared-regular displacements. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

def down (b : Reservoir Ω) (n : ℕ) : Band b := ⟨1/((n:ℝ)+1), by positivity⟩

def displace (u : Source Ω) (n : ℕ) (f : Cloud b) : Cloud b where
  val i := f i - (down b n).mask i * u i
  bm := f.bm.sub ((down b n).maskBM.mul u.bm)
  reg := by
    simpa only [mul_sub,mul_assoc] using f.reg.sub ((down b n).mask_reg.mul u.bm)

def translate (u : Source Ω) (n : ℕ) : Vec (Cloud b) →ₗ[ℝ] Vec (Cloud b) :=
  send (displace u n) (fun _ => 1)

theorem displace_inner (u : Source Ω) (n : ℕ) (f g : Cloud b) :
    innerK (displace u n f) (displace u n g) = innerK f g := by
  rw [inner_action,inner_action]
  simp only [action,displace,sub_sub_sub_cancel_right]

theorem translate_inner (u : Source Ω) (n : ℕ) (v w : Vec (Cloud b)) :
    br innerK (translate u n v) (translate u n w) = br innerK v w := by
  rw [translate,br_send,br_send']
  simp only [displace_inner,one_mul]

def offset (r u : Source Ω) : Source Ω := ⟨fun i => r i - u i,r.bm.sub u.bm⟩

theorem energy_limit (r u : Source Ω) (f g : Cloud b) :
    Tendsto (fun n => energyK r (displace u n f) (displace u n g)) atTop
      (𝓝 (energyK (offset r u) f g)) := by
  let bound := fun f : Cloud b => fun i => |shifted r f i| + |u i|
  have hb (f : Cloud b) : BM (bound f) := (shiftedBM r f).abs.add u.bm.abs
  have hl (f : Cloud b) (n : ℕ) (i : Ω) :
      |shifted r (displace u n f) i| ≤ bound f i := by
    simp only [bound,shifted,displace,Band.mask]
    split
    · rw [one_mul,sub_add_eq_add_sub]
      exact abs_sub _ _
    · simp
  simp only [energyK,displace_inner]
  apply Tendsto.mul_const
  refine tendsto_integral_of_dominated_convergence (fun i => bound f i * bound g i)
    (fun _ => ((shiftedBM r _).mul (shiftedBM r _)).meas.aestronglyMeasurable)
    (((hb f).mul (hb g)).int _) (fun n => .of_forall fun i => ?_) (.of_forall fun i => ?_)
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hl f n i) (hl g n i) (abs_nonneg _)
      ((abs_nonneg _).trans (hl f n i))
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds (b.pos i))] with n hn
    have h : (down b n).d ≤ b.ω i := hn
    simp only [displace,shifted,offset,Band.mask,ite_eq_left h]
    ring

theorem translate_energy (r u : Source Ω) (v w : Vec (Cloud b)) :
    Tendsto (fun n => br (energyK r) (translate u n v) (translate u n w)) atTop
      (𝓝 (br (energyK (offset r u)) v w)) := by
  simp only [translate,br_send,br_send',one_mul]
  exact br_tendsto (K := fun n f g => energyK r (displace u n f) (displace u n g))
    (energy_limit r u) v w

namespace Net
variable {V C : Type} [Fintype V] [Fintype C] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : Net V C) {p : ℝ}

def relative (u : V → ℝ) (i : C) := offset (charge (T.r i)) (charge u)

def relativeField (u : V → ℝ) (v : C → Packet V p) :=
  ∑ i, br (energyK (T.relative u i)) (v i) (v i)

theorem relative_trial {t U : ℝ} (h : BddBelow (T.quotients p t U))
    (u : V → ℝ) {v : C → Packet V p} (hv : 0 < size v) :
    T.bottom p t U * size v ≤ T.relativeField u v + U*T.penalty v - t*T.kinetic v v := by
  let w : ℕ → C → Packet V p := fun n i => translate (charge u) n (v i)
  have hs (n : ℕ) : size (w n) = size v := by simp only [w,size,translate_inner]
  have he : Tendsto (fun n => T.fieldEnergy (w n)) atTop (𝓝 (T.relativeField u v)) :=
    tendsto_finsetSum _ fun i _ => translate_energy (charge (T.r i)) (charge u) _ _
  refine ge_of_tendsto ((he.add_const (U*T.penalty v)).sub_const (t*T.kinetic v v))
    (.of_forall fun n => ?_)
  have hh := T.bottom_le h (v := w n) (by rwa [hs])
  rw [hs,energy] at hh
  simpa only [penalty,kinetic,w,translate_inner] using hh

end Net

end Fock
end Ohmic
