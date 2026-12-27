module

public import Ohmic.DetectAverage
public import Ohmic.WindPersist

/-! A zero Gaussian response would force the undamped one-species integral to vanish. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]

open Bath

variable {μ : Measure (Line V M)} [IsFiniteMeasure μ]

omit [∀ j, IsFiniteMeasure (ρ j)] in
theorem active_at (hβ : 0 < β) {j : V} (ha : 0 < ρ j univ) :
    ActiveAt (extended β u ρ) j := by
  intro a b c d ha' hab hb hc hcd hd
  rw [extended,add_apply]
  exact (full_at β ρ hβ ha a b c d ha' hab hb hc hcd hd).trans_le le_self_add

theorem detected (hβ : 0 < β) (j : V) :
    ∀ᵐ q ∂mix β (ρ j), Gram.Detect μ (extended β u ρ) signal
      (fun x => signal (x,j,q) * signal (x,j,q)) := by
  by_cases hz : ρ j univ = 0
  · rw [ae_iff]
    exact measure_mono_null (subset_univ _) ((mass β (ρ j)).trans hz)
  have ha := active_at β u ρ hβ (pos_of_ne_zero hz)
  filter_upwards [Reverse.mix_ae β (ρ j) ae_time] with q h
  have hh : Gram.Detect μ (extended β u ρ) signal (fun x => signal (x,j,q)) := by
    simp only [signal,h.2.1.le,ite_true]
    exact fun _ hf => Sample.detect_on ha (Ioo_subset_Ioc_self h.1) (Ioo_subset_Ioc_self h.2)
      hf.1 (hf.obs signalBM)
  exact hh.mul hh

theorem bath_norm (hβ : 0 < β) :
    Gram.Detect μ (extended β u ρ) signal
      (fun x => Gram.cov (bath β ρ) signal (x,x)) := by
  have hs := signalBM (V:=V) (M:=M)
  have he (x : Line V M) :
      Gram.cov (bath β ρ) signal (x,x) = β/2 * ∑ j,
        ∫ q, signal (x,j,q) * signal (x,j,q) ∂mix β (ρ j) :=
    bathIntegral β ρ ((hs.sect x).mul (hs.sect x)) hβ.le
  simp only [he]
  refine (Gram.Detect.const _).mul (Gram.Detect.sum _ ?_ hs)
  intro j _
  let F := fun p : Line V M × (ℝ × ℝ) => signal (p.1,j,p.2)
  have hf : BM F := hs.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact Gram.Detect.integral hs (hf.mul hf) (detected β u ρ hβ j)

theorem recover (hβ : 0 < β) (hu : u ≤ 0) {f : Line V M → ℝ}
    (hc : Gram.Null μ (extended β u ρ) signal (fun x => f x * dress β u x)) :
    ∫ x, f x ∂μ = 0 := by
  have hs := signalBM (V:=V) (M:=M)
  have hn := Gram.Detect.exponential hs
    ((Gram.covBM (bath β ρ) hs).comp (measurable_id.prodMk measurable_id))
    (bath_norm β u ρ hβ (μ:=μ))
  have hh := (hn hc).mean hs
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) hh
  have hp : 0 ≤ -(β*u)/2 := div_nonneg
    (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hu)) (by norm_num)
  have hw := (hs.sect x).mul (hs.sect x)
  let a := ENNReal.ofReal (-(β*u)/2)
  have : IsFiniteMeasure (a • ghost V) := by
    rw [isFiniteMeasure_iff,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hg : (∫ i, signal (x,i)*signal (x,i) ∂ghost V) = overlap x x := by
    rw [ghostIntegral hw]
    norm_num [signal,overlap]
  simp only [Gram.damp,dress,Gram.cov,extended,id_eq]
  rw [integral_add_measure (hw.int (bath β ρ))
    (hw.int (ENNReal.ofReal (-(β*u)/2) • ghost V)),integral_smul_measure,
    ENNReal.toReal_ofReal hp,smul_eq_mul,hg]
  simp only [mul_assoc,← Real.exp_add]
  ring_nf
  simp

end Ohmic.Fourier
