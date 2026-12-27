module

public import Ohmic.LevelCost

/-! The unit row sum converts the diagonal counterterm to a difference square. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {a : ℝ} {r : ℝ → ℝ}

def action (a : ℝ) (r : ℝ → ℝ) :=
  ∫ p, kernel a p.1 p.2 * (r p.1 - r p.2)^2 ∂times

theorem kernel_int (a : ℝ) {F : ℝ × ℝ → ℝ} (hF : BM F) :
    Integrable (fun p => kernel a p.1 p.2 * F p) times := by
  have hk : Continuous (fun p : ℝ × ℝ => kernel a p.1 p.2) := by
    unfold kernel wave
    fun_prop
  obtain ⟨c,hc⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨d,hd,h⟩ := hF.bound
  refine Integrable.of_bound (hk.measurable.mul hF.meas).aestronglyMeasurable (c*d) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_time,
    Measure.quasiMeasurePreserving_snd.ae ae_time] with p hp hq
  rw [norm_mul]
  exact mul_le_mul (hc p ⟨Ioo_subset_Icc_self hp,Ioo_subset_Icc_self hq⟩)
    (by simpa only [Real.norm_eq_abs] using h p) (norm_nonneg _) ((norm_nonneg _).trans
      (hc p ⟨Ioo_subset_Icc_self hp,Ioo_subset_Icc_self hq⟩))

theorem action_eq (a : ℝ) (hr : BM r) :
    action a r = 2 * ((∫ t, r t^2 ∂unitTime) - cross a r) := by
  let F (p : ℝ × ℝ) := kernel a p.1 p.2 * r p.1^2
  have hf : Integrable F times := kernel_int a ((hr.comp measurable_fst).pow 2)
  have hg := kernel_int a ((hr.comp measurable_fst).mul (hr.comp measurable_snd))
  have he : (∫ p, F p ∂times) = ∫ t, r t^2 ∂unitTime := by
    rw [integral_prod _ hf]
    refine integral_congr_ae ?_
    filter_upwards [ae_time] with t ht
    simp only [F,integral_mul_const,Bath.row a (Ioo_subset_Icc_self ht),one_mul]
  rw [action,cross,mul_sub,← he,← sym_value hf,← integral_const_mul,
    ← integral_sub (sym_int hf) (hg.const_mul 2)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [F,sym,Prod.fst_swap,Prod.snd_swap]
  rw [kernel_symm a p.2 p.1]
  ring

end Ohmic.Level
