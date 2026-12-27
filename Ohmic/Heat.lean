module

public import Ohmic.Band

/-! Heat and excitation kernels of the displaced high oscillators. -/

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

def dec (b : Reservoir Ω) (s : ℝ) (i : Ω) := Real.exp (-(s*b.ω i))

theorem decBM (b : Reservoir Ω) {s : ℝ} (hs : 0 ≤ s) : BM (dec b s) :=
  ⟨(measurable_const.mul b.meas).neg.exp, 1, one_pos.le, fun i => by
    rw [dec,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (b.pos i).le))⟩

theorem dec_add (s t : ℝ) (i : Ω) : dec b (s+t) i = dec b s i * dec b t i := by
  rw [dec,dec,dec,add_mul, neg_add, Real.exp_add]

theorem dec_anti {s t : ℝ} (h : s ≤ t) (i : Ω) : dec b t i ≤ dec b s i :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (b.pos i).le))

def corr (s : ℝ) (f g : Cloud b) : ℝ := ∫ i,
  dec b s i * ((b.ω i)⁻¹ * D.high r f i * D.high r g i) ∂b.μ

def qK (s : ℝ) (f g : Cloud b) := D.base r f g * (Real.exp (D.corr r s f g) - 1)

theorem corrBM {s : ℝ} (hs : 0 ≤ s) (f g : Cloud b) :
    BM (fun i => dec b s i * ((b.ω i)⁻¹ * D.high r f i * D.high r g i)) :=
  (decBM b hs).mul ((D.high r f).reg.mul (D.high r g).bm)

@[simp] theorem corr_zero (f g : Cloud b) :
    D.corr r 0 f g = cov (D.high r f) (D.high r g) := by
  simp [corr,dec,cov]

theorem q_zero (f g : Cloud b) : D.qK r 0 f g = innerK f g - D.base r f g := by
  rw [qK,corr_zero,mul_sub,mul_one,D.reconstruct r]

theorem br_q_zero (v w : Vec (Cloud b)) :
    br (D.qK r 0) v w = br innerK v w - br (D.base r) v w := by
  rw [← br_minus]
  congr 1
  exact funext fun x => funext (D.q_zero r x)

theorem psd_corr {s : ℝ} (hs : 0 ≤ s) : PSD (D.corr r s) := by
  refine PSD.integral (A := fun i f g =>
    dec b s i * ((b.ω i)⁻¹ * D.high r f i * D.high r g i)) (.of_forall fun i => ?_)
      (fun f g => (D.corrBM r hs f g).int _)
  simp only [mul_assoc]
  exact ((PSD.rank (fun f => D.high r f i)).scale
    (inv_pos.mpr (b.pos i)).le).scale (Real.exp_nonneg _)

theorem psd_q {s : ℝ} (hs : 0 ≤ s) : PSD (D.qK r s) :=
  (D.psd_base r).mul (D.psd_corr r hs).exp_sub_one

theorem corr_mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    PSD (fun f g => D.corr r s f g - D.corr r t f g) := by
  let A := fun i (f g : Cloud b) =>
    (dec b s i - dec b t i) * ((b.ω i)⁻¹ * D.high r f i * D.high r g i)
  have ha (i : Ω) : PSD (A i) := by
    unfold A
    simp only [mul_assoc]
    exact ((PSD.rank (fun f => D.high r f i)).scale
      (inv_pos.mpr (b.pos i)).le).scale (sub_nonneg.mpr (dec_anti ht i))
  have hi (f g : Cloud b) : Integrable (fun i => A i f g) b.μ :=
    (((decBM b hs).sub (decBM b (hs.trans ht))).mul
      ((D.high r f).reg.mul (D.high r g).bm)).int _
  convert PSD.integral (.of_forall ha) hi using 1
  funext f g
  rw [corr,corr,← integral_sub ((D.corrBM r hs f g).int _)
    ((D.corrBM r (hs.trans ht) f g).int _)]
  simp only [A,sub_mul]

theorem q_mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (v : Vec (Cloud b)) :
    br (D.qK r t) v v ≤ br (D.qK r s) v v := by
  apply PSD.br_le
  have he := (D.psd_corr r (hs.trans ht)).exp_mono (D.corr_mono r hs ht)
  convert (D.psd_base r).mul he using 1
  funext x y
  unfold qK
  ring

theorem q_block {s : ℝ} (hs : 0 ≤ s) :
    PSD (fun x y : Cloud b × NNReal => D.qK r (s + x.2 + y.2) x.1 y.1) := by
  apply ((D.psd_base r).pull Prod.fst).mul
  apply PSD.exp_sub_one
  refine PSD.integral (A := fun i (x y : Cloud b × NNReal) =>
    dec b (s + x.2 + y.2) i * ((b.ω i)⁻¹ * D.high r x.1 i * D.high r y.1 i))
    (.of_forall fun i => ?_) (fun x y => (D.corrBM r (by positivity) x.1 y.1).int _)
  convert ((PSD.rank (fun x : Cloud b × NNReal => dec b x.2 i * D.high r x.1 i)).scale
    (inv_pos.mpr (b.pos i)).le).scale (show 0 ≤ dec b s i from Real.exp_nonneg _) using 1
  funext x y
  simp only [dec_add]
  ring


def timed (a : NNReal) : Vec (Cloud b) →ₗ[ℝ] Vec (Cloud b × NNReal) :=
  send (fun f => (f,a)) (fun _ => 1)

theorem br_timed (s : ℝ) (a c : NNReal) (v w : Vec (Cloud b)) :
    br (fun x y : Cloud b × NNReal => D.qK r (s + x.2 + y.2) x.1 y.1)
      (timed a v) (timed c w) = br (D.qK r (s + a + c)) v w := by
  rw [timed,timed,br_send,br_send']
  simp only [one_mul]

theorem finite_diff {s ε : ℝ} (hs : 0 ≤ s) (he : 0 ≤ ε) (v w : Vec (Cloud b)) :
    2 * ε * (br (D.qK r s) v w - br (D.qK r (s+ε)) v w) ≤
    (br (D.qK r s) v v - br (D.qK r (s+ε)) v v) -
    (br (D.qK r (s+ε)) v v - br (D.qK r (s+ε+ε)) v v) +
    ε^2 * br (D.qK r s) w w := by
  let a : NNReal := ⟨ε,he⟩
  have h := (D.q_block r hs).nn (timed 0 v - timed a v - ε • timed 0 w)
  simp only [br_sub,br_sub',br_smul,br_smul', D.br_timed r s 0 0, D.br_timed r s a 0,
    D.br_timed r s 0 a, D.br_timed r s a a, NNReal.coe_zero,add_zero,
    show (a:ℝ) = ε from rfl, (D.psd_q r hs).swap w v, (D.psd_q r (add_nonneg hs he)).swap w v] at h
  linarith

end Band

end Fock
end Ohmic
