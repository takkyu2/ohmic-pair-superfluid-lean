module

public import Ohmic.Heat

/-! Exact diagonal propagation of unnormalised exponential vectors. -/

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

def c (b : Reservoir Ω) (s : NNReal) := Band.dec b s

def w (b : Reservoir Ω) (s : NNReal) (i : Ω) :=
  (1-c b s i) / b.ω i

theorem cBM (b : Reservoir Ω) : BM (c b s) := Band.decBM _ s.2

theorem c_pos (i : Ω) : 0 < c b s i := Real.exp_pos _

theorem c_le (i : Ω) : c b s i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg s.coe_nonneg (b.pos i).le))

theorem w_nn (i : Ω) : 0 ≤ w b s i :=
  div_nonneg (sub_nonneg.mpr (c_le s i)) (b.pos i).le

theorem w_le (i : Ω) : w b s i ≤ s := by
  rw [w,div_le_iff₀ (b.pos i),c,Band.dec]
  linarith [Real.add_one_le_exp (-((s:ℝ)*b.ω i))]

theorem w_ge (i : Ω) : (s:ℝ) * c b s i ≤ w b s i := by
  rw [w,le_div_iff₀ (b.pos i),c,Band.dec,Real.exp_neg]
  have hp := Real.exp_pos ((s:ℝ)*b.ω i)
  field_simp
  linarith [Real.add_one_le_exp ((s:ℝ)*b.ω i)]

theorem wBM (b : Reservoir Ω) : BM (w b s) :=
  ⟨(measurable_const.sub (cBM s b).meas).div b.meas,s,s.coe_nonneg,fun i => by
    rw [abs_of_nonneg (w_nn s i)]; exact w_le s i⟩

def update (f : Cloud b) : Cloud b where
  val i := c b s i * shifted r f i - r i
  bm := ((cBM s b).mul (shiftedBM ..)).sub r.bm
  reg := by
    have he : (fun i => (b.ω i)⁻¹ * (c b s i * shifted r f i - r i)) =
        (fun i => c b s i * ((b.ω i)⁻¹ * f i) - w b s i * r i) := by
      funext i
      rw [w,shifted,div_eq_mul_inv]
      ring
    rw [he]
    exact ((cBM s b).mul f.reg).sub ((wBM s b).mul r.bm)

theorem shift_update (f : Cloud b) (i : Ω) :
    shifted r (update r s f) i = c b s i * shifted r f i := by
  change (c b s i * shifted r f i - r i) + r i = _
  ring

theorem add_c (i : Ω) : c b (s+t) i = c b s i * c b t i := Band.dec_add _ _ _

theorem add_w (i : Ω) : w b (s+t) i = w b t i + w b s i * c b t i := by
  rw [w,w,w,add_c];ring

theorem compose (f : Cloud b) : update r s (update r t f) = update r (s+t) f := by
  apply Cloud.ext
  funext i
  simp only [update,shifted,add_c]
  ring

def dlog (f : Cloud b) := ∫ i, w b s i * r i * shifted r f i ∂b.μ

def coef (f : Cloud b) := Real.exp (-dlog r s f +
    cov (update r s f) (update r s f)/2 - cov f f/2)

def S : Vec (Cloud b) →ₗ[ℝ] Vec (Cloud b) := send (update r s) (coef r s)

def ek (f : Cloud b) := Real.exp (cov f f/2) • ket f

theorem dlogBM (f : Cloud b) : BM (fun i => w b s i * r i * shifted r f i) :=
  ((wBM s b).mul r.bm).mul (shiftedBM ..)

theorem add_log (f : Cloud b) : dlog r (s+t) f = dlog r t f + dlog r s (update r t f) := by
  rw [dlog,dlog,dlog, ← integral_add ((dlogBM r t f).int _) ((dlogBM r s _).int _)]
  apply integral_congr_ae
  filter_upwards with i
  rw [shift_update,add_w];ring

theorem S_comp (v : Vec (Cloud b)) : S r s (S r t v) = S r (s+t) v := by
  induction v using packet_induction with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw]
  | atom a f =>
    simp only [S,map_smul,send_atom,smul_smul,coef,compose,add_log]
    rw [mul_assoc,← Real.exp_add]
    congr 3
    ring

theorem S_exp (f : Cloud b) : S r s (ek f) =
    Real.exp (-dlog r s f) • ek (update r s f) := by
  rw [ek,S,map_smul,send_atom,ek,smul_smul,smul_smul,coef,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem ek_inner (f g : Cloud b) : br innerK (ek f) (ek g) = Real.exp (cov f g) := by
  rw [ek,ek,br_smul,br_smul',br_kk,innerK,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

def work (f g : Cloud b) := ∫ i, w b s i * shifted r f i * shifted r g i ∂b.μ

theorem workBM (f g : Cloud b) : BM (fun i => w b s i * shifted r f i * shifted r g i) :=
  ((wBM s b).mul (shiftedBM ..)).mul (shiftedBM ..)

theorem work_id (f g : Cloud b) :
    cov f (update r s g) - dlog r s g = cov f g - work r s f g := by
  rw [cov,cov,dlog,work,← integral_sub ((f.reg.mul (update r s g).bm).int _)
    ((dlogBM r s g).int _),← integral_sub ((f.reg.mul g.bm).int _)
    ((workBM r s f g).int _)]
  apply integral_congr_ae
  filter_upwards with i
  simp only [update,shifted,w,div_eq_mul_inv]
  ring

def K (f g : Cloud b) := innerK f g * Real.exp (-work r s f g)

theorem S_inner (v u : Vec (Cloud b)) : br innerK v (S r s u) = br (K r s) v u := by
  rw [S,br_send']
  congr 1
  funext f g
  simp only [coef,innerK,K,← Real.exp_add]
  congr 1
  linarith only [work_id r s f g]

theorem sym (f g : Cloud b) : K r s f g = K r s g f := by
  rw [K,K,(psd_inner b).symm]
  congr 3
  unfold work
  apply integral_congr_ae
  filter_upwards with i
  ring

theorem S_left (v u : Vec (Cloud b)) : br innerK (S r s v) u = br (K r s) v u := by
  rw [(psd_inner b).swap,S_inner,br_swap (sym r s)]

theorem SS (v u : Vec (Cloud b)) :
    br innerK (S r s v) (S r s u) = br (K r (s+s)) v u := by
  rw [S_left,← S_inner,S_comp,S_inner]

end Flow

end Fock
end Ohmic
