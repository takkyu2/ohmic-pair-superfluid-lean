module

public import Ohmic.Scalars
public import Ohmic.Order

/-! The coherent-vector form of independent oscillators, including a linear source. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

namespace Fock

open Classical

/-!
The one-oscillator measure is the reorganization measure, not the mode
count. The (real) coherent amplitude in the corresponding one-boson
space L²(μ) is f / √ω. We take a form core with f, f / ω bounded.
-/

structure Reservoir (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  finite : IsFiniteMeasure μ
  ω : Ω → ℝ
  meas : Measurable ω
  pos : ∀ i, 0 < ω i

attribute [instance] Reservoir.finite

variable {Ω : Type} [MeasurableSpace Ω]

structure Source (Ω : Type) [MeasurableSpace Ω] where
  val : Ω → ℝ
  bm : BM val

instance : CoeFun (Source Ω) (fun _ => Ω → ℝ) := ⟨Source.val⟩

@[ext] structure Cloud (b : Reservoir Ω) where
  val : Ω → ℝ
  bm : BM val
  reg : BM (fun i => (b.ω i)⁻¹ * val i)

instance {b : Reservoir Ω} : CoeFun (Cloud b) (fun _ => Ω → ℝ) := ⟨Cloud.val⟩

variable {b : Reservoir Ω}

def vacuum (b : Reservoir Ω) : Cloud b :=
  ⟨fun _ => 0,BM.const _,by simpa using (BM.const (X := Ω) 0)⟩

def cov (f g : Cloud b) : ℝ := ∫ i, (b.ω i)⁻¹ * f i * g i ∂b.μ

def innerK (f g : Cloud b) : ℝ := Real.exp (-(cov f f)/2 - cov g g/2 + cov f g)

def shifted (r : Source Ω) (f : Cloud b) (i : Ω) := f i + r i

def energyK (r : Source Ω) (f g : Cloud b) : ℝ :=
  (∫ i, shifted r f i * shifted r g i ∂b.μ) * innerK f g

theorem shiftedBM (r : Source Ω) (f : Cloud b) : BM (shifted r f) := f.bm.add r.bm

theorem psd_weighted {X : Type} {d : Ω → ℝ} (hd : ∀ i, 0 ≤ d i)
    (f : X → Ω → ℝ) (hi : ∀ x y, Integrable (fun i => d i * f x i * f y i) b.μ) :
    PSD (fun x y => ∫ i, d i * f x i * f y i ∂b.μ) := by
  refine PSD.integral (A := fun i x y => d i * f x i * f y i) (.of_forall fun i => ?_) hi
  simp only [mul_assoc]
  exact (PSD.rank (fun x => f x i)).scale (hd i)

theorem psd_cov (b : Reservoir Ω) : PSD (cov (b := b)) :=
  psd_weighted (b := b) (d := fun i => (b.ω i)⁻¹) (fun i => (inv_pos.mpr (b.pos i)).le)
    Cloud.val (fun f g => (f.reg.mul g.bm).int _)

theorem psd_inner (b : Reservoir Ω) : PSD (innerK (b := b)) := by
  have h := (PSD.rank (fun f : Cloud b => Real.exp (-(cov f f)/2))).mul (psd_cov b).exp
  change PSD (fun f g : Cloud b => innerK f g)
  simpa only [innerK,← Real.exp_add,neg_div,sub_eq_add_neg] using h

theorem psd_energy (b : Reservoir Ω) (r : Source Ω) : PSD (energyK (b := b) r) := by
  apply PSD.mul _ (psd_inner b)
  exact PSD.integral (A := fun i f g => shifted r f i * shifted r g i)
    (.of_forall fun i => PSD.rank (fun f => shifted r f i))
    (fun f g => ((shiftedBM r f).mul (shiftedBM r g)).int _)

@[simp] theorem norm_cloud (f : Cloud b) : innerK f f = 1 := by
  unfold innerK
  ring_nf
  rw [Real.exp_zero]

@[simp] theorem cov_vac (f : Cloud b) : cov f (vacuum b) = 0 := by simp [cov,vacuum]
@[simp] theorem vac_cov (f : Cloud b) : cov (vacuum b) f = 0 := by simp [cov,vacuum]

def action (f g : Cloud b) (i : Ω) := ((b.ω i)⁻¹ * (f i - g i) * (f i - g i)) / 2

theorem actionBM (f g : Cloud b) : BM (action f g) := by
  have h := ((f.reg.sub g.reg).mul (f.bm.sub g.bm)).mul (BM.const (2:ℝ)⁻¹)
  change BM (fun i => action f g i)
  simpa only [action,div_eq_mul_inv, mul_sub] using h

theorem inner_action (f g : Cloud b) : innerK f g = Real.exp (-(∫ i, action f g i ∂b.μ)) := by
  unfold innerK cov
  congr 1
  rw [← integral_neg,← integral_div,← integral_div,
    ← integral_sub (((f.reg.mul f.bm).neg.int _).div_const 2) (((g.reg.mul g.bm).int _).div_const 2),
    ← integral_add ((((f.reg.mul f.bm).neg.int _).div_const 2).sub'
      (((g.reg.mul g.bm).int _).div_const 2)) ((f.reg.mul g.bm).int _),← integral_neg]
  apply integral_congr_ae
  filter_upwards with i
  unfold action
  ring

theorem action_nn (f g : Cloud b) (i : Ω) : 0 ≤ action f g i := by
  unfold action
  rw [mul_assoc]
  exact div_nonneg (mul_nonneg (inv_pos.mpr (b.pos i)).le (mul_self_nonneg _)) (by norm_num)

theorem inner_le (f g : Cloud b) : innerK f g ≤ 1 := by
  rw [inner_action,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (integral_nonneg (action_nn f g))


end Fock
end Ohmic
