module

public import Ohmic.Flow

/-! A static cost in the diagonal heat kernel and its two energy comparisons. -/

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

variable (e : ℝ)

def D : Vec (Cloud b) →ₗ[ℝ] Vec (Cloud b) := Real.exp (-((s:ℝ)*e)) • S r s

def L (f g : Cloud b) := Real.exp (-((s:ℝ)*e)) * K r s f g

def W (f g : Cloud b) := (s:ℝ)*e + work r s f g

def M (f g : Cloud b) := e + ∫ i, shifted r f i * shifted r g i ∂b.μ

def H (f g : Cloud b) := e + ∫ i, c b s i * shifted r f i * shifted r g i ∂b.μ

theorem HBM (f g : Cloud b) : BM (fun i => c b s i * shifted r f i * shifted r g i) :=
  ((cBM s b).mul (shiftedBM ..)).mul (shiftedBM ..)

theorem D_inner (v u : Vec (Cloud b)) : br innerK v (D r s e u) = br (L r s e) v u := by
  rw [D,LinearMap.smul_apply,br_smul',S_inner,← br_mul]
  rfl

theorem D_left (v u : Vec (Cloud b)) : br innerK (D r s e v) u = br (L r s e) v u := by
  rw [D,LinearMap.smul_apply,br_smul,S_left,← br_mul]
  rfl

theorem D_comp (v : Vec (Cloud b)) : D r s e (D r t e v) = D r (s+t) e v := by
  simp only [D,LinearMap.smul_apply,map_smul,S_comp,smul_smul,← Real.exp_add,NNReal.coe_add,
    add_mul,neg_add]
  rw [add_comm (-(↑t * e))]

theorem DD (v u : Vec (Cloud b)) :
    br innerK (D r s e v) (D r s e u) = br (L r (s+s) e) v u := by
  rw [D_left,← D_inner,D_comp,D_inner]

theorem DD_energy (v u : Vec (Cloud b)) :
    br (energyK r) (D r s e v) (D r s e u) + e * br innerK (D r s e v) (D r s e u) =
      br (fun f g => H r (s+s) e f g * L r (s+s) e f g) v u := by
  rw [DD,← br_mul]
  have he (f g : Cloud b) :
      Real.exp (-((s:ℝ)*e)) * (Real.exp (-((s:ℝ)*e)) *
        (coef r s g * (coef r s f * innerK (update r s f) (update r s g)))) = L r (s+s) e f g := by
    have h := DD r s e (ket f) (ket g)
    rw [D,LinearMap.smul_apply,LinearMap.smul_apply,br_smul,br_smul',S,
      br_send,br_send',br_kk,br_kk] at h
    exact h
  rw [D,LinearMap.smul_apply,LinearMap.smul_apply,br_smul,br_smul',S,br_send,br_send',
    ← br_mul,← br_mul,← br_plus]
  congr 1
  funext f g
  have h1 : (∫ i, shifted r (update r s f) i * shifted r (update r s g) i ∂b.μ) =
      ∫ i, c b (s+s) i * shifted r f i * shifted r g i ∂b.μ := by
    apply integral_congr_ae
    filter_upwards with i
    rw [shift_update,shift_update,add_c]
    ring
  rw [energyK,h1,H,← he]
  ring

theorem L_psd (b : Reservoir Ω) : PSD (L (b := b) r s e) := by
  refine ⟨fun f g => by rw [L,L,sym r s f g],fun v => ?_⟩
  have h : s/2+s/2 = s := add_halves _
  rw [← h,← DD]
  exact (psd_inner _).nn _

theorem L_reconstruct (f g : Cloud b) :
    L r s e f g * Real.exp (W r s e f g) = innerK f g := by
  rw [L,K,W]
  calc
    _ = innerK f g * Real.exp (-((s:ℝ)*e) - work r s f g + ((s:ℝ)*e + work r s f g)) := by
      simp only [Real.exp_add,sub_eq_add_neg];ring
    _ = _ := by ring_nf; simp

theorem work_psd (b : Reservoir Ω) : PSD (work (b := b) r s) :=
  psd_weighted (b := b) (d := w b s) (w_nn s) (shifted r)
    (fun f g => (workBM r s f g).int _)

theorem W_psd (b : Reservoir Ω) (he : 0 ≤ e) : PSD (W (b := b) r s e) := by
  have h := (PSD.one (X := Cloud b)).scale (mul_nonneg s.coe_nonneg he)
  simp only [mul_one] at h
  exact h.add (work_psd r s b)

theorem pre_psd (b : Reservoir Ω) :
    PSD (fun f g : Cloud b => (s:ℝ)*M r e f g - W r s e f g) := by
  have h (f g : Cloud b) : BM (fun i => ((s:ℝ) - w b s i) * shifted r f i * shifted r g i) :=
    (((BM.const _).sub (wBM s b)).mul (shiftedBM ..)).mul (shiftedBM ..)
  convert psd_weighted (b := b) (d := fun i => (s:ℝ)-w b s i)
    (fun i => sub_nonneg.mpr (w_le s i)) (shifted r) (fun f g => (h f g).int _) using 1
  funext f g
  rw [M,W,work,mul_add,add_sub_add_left_eq_sub,← integral_const_mul,
    ← integral_sub (((BM.const _).mul ((shiftedBM r f).mul (shiftedBM r g))).int _)
      ((workBM r s f g).int _)]
  simp only [sub_mul,mul_assoc]

theorem post_psd (b : Reservoir Ω) :
    PSD (fun f g : Cloud b => W r s e f g - (s:ℝ)*H r s e f g) := by
  have h (f g : Cloud b) : BM (fun i => (w b s i - (s:ℝ)*c b s i) * shifted r f i * shifted r g i) :=
    (((wBM s b).sub ((BM.const _).mul (cBM s b))).mul (shiftedBM ..)).mul (shiftedBM ..)
  convert psd_weighted (b := b) (d := fun i => w b s i-(s:ℝ)*c b s i)
    (fun i => sub_nonneg.mpr (w_ge s i)) (shifted r) (fun f g => (h f g).int _) using 1
  funext f g
  rw [H,W,work,mul_add,add_sub_add_left_eq_sub,← integral_const_mul,
    ← integral_sub ((workBM r s f g).int _) (((BM.const _).mul (HBM r s f g)).int _)]
  simp only [sub_mul,mul_assoc]

end Flow

end Fock
end Ohmic
