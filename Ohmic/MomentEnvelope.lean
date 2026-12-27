module

public import Ohmic.MomentDilation

/-! Convergence of both inverse moments without a probabilistic approximation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Laplace

open Classical

open Real

variable {b d t : ℝ}

theorem weight_int (hb : 1 < b) : IntegrableOn (weight b) (Ioi 0) := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (1/(b-1)) 0 _
    (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [id_eq,Real.norm_eq_abs,abs_of_pos (weight_pos _ _)]
    rw [weight_integral hb ht]
    exact sub_le_self _ (first_pos hb _).le
  · intro i
    exact ((weight_cont b).mono (show Icc 0 (id i) ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

theorem weight_value (hb : 1 < b) :
    (∫ s in Ioi (0:ℝ), weight b s) = 1/(b-1) := by
  have ht := (first_vanish hb).const_sub (1/(b-1))
  rw [sub_zero] at ht
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 (weight_int hb)
      (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t hs
  exact (weight_integral hb hs).symm

theorem weight_time (hb : 2 < b) :
    IntegrableOn (fun s => s * weight b s) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), s * weight b s) = 1/((b-1)*(b-2)) := by
  have h : 1 < b-1 := by linarith
  have g : 1 < b := by linarith
  have he : EqOn (fun s => s * weight b s) (fun s => weight (b-1) s - weight b s) (Ioi (0:ℝ)) := by
    intro s hs
    change s * weight b s = weight (b-1) s - weight b s
    rw [weight_step b (mem_Ioi.mp hs).le]
    ring
  refine ⟨((weight_int h).sub (weight_int g)).congr_fun he.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub (weight_int h) (weight_int g), weight_value h, weight_value g,
    show b-1-1=b-2 by ring]
  have h1 : 0 < b-1 := by linarith
  have h2 : 0 < b-2 := by linarith
  field_simp
  ring

end Ohmic.Fock.Laplace
