module

public import Ohmic.Moments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The exact inverse moment of the cut band, defined by an absolutely convergent integral. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Laplace

open Classical

variable {b d t : ℝ}

def inverseMoment (b d : ℝ) :=
  ∫ s in Ioi (0:ℝ), q b d * (Real.exp (b * R d s) - 1)

theorem moment_eq (b : ℝ) (hd : 0 < d) :
    inverseMoment b d = ∫ s in Ioi (0:ℝ), G b d s := by
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => (G_eq hd (le_of_lt hs) b).symm

theorem G_int (hb : 1 < b) (hd : 0 < d) : IntegrableOn (G b d) (Ioi 0) := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (crude b) 0 _ (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    change (∫ s in (0:ℝ)..t, ‖G b d s‖) ≤ _
    rw [intervalIntegral.integral_of_le ht]
    apply le_trans (le_of_eq ?_) (coarse_bound hb hd ht)
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      (Real.norm_of_nonneg (G_nn (by linarith) hd hs.1.le))
  · intro i
    exact ((G_cont b hd).mono (show Icc 0 (id i) ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

theorem moment_integrable (hb : 1 < b) (hd : 0 < d) :
    IntegrableOn (fun s => q b d * (Real.exp (b * R d s) - 1)) (Ioi (0:ℝ)) := by
  refine (G_int hb hd).congr_fun ?_ measurableSet_Ioi
  exact fun s hs => G_eq hd (le_of_lt hs) b

theorem G_limit (hb : 1 < b) (hd : 0 < d) :
    Tendsto (fun t => ∫ s in (0:ℝ)..t, G b d s) atTop (𝓝 (inverseMoment b d)) := by
  rw [moment_eq b hd]
  exact intervalIntegral_tendsto_integral_Ioi 0 (G_int hb hd) tendsto_id

theorem interval_le_moment (hb : 1 < b) (hd : 0 < d) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, G b d s) ≤ inverseMoment b d := by
  rw [intervalIntegral.integral_of_le ht, moment_eq b hd]
  refine setIntegral_mono_set (G_int hb hd) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact G_nn (by linarith) hd (le_of_lt hx)
  · exact Eventually.of_forall fun _ hs => hs.1

theorem moment_nn (hb : 1 < b) (hd : 0 < d) : 0 ≤ inverseMoment b d := by
  simpa using interval_le_moment hb hd (le_refl (0:ℝ))

theorem moment_coarse (hb : 1 < b) (hd : 0 < d) : inverseMoment b d ≤ crude b :=
  le_of_tendsto (G_limit hb hd) ((eventually_ge_atTop _).mono fun _ => coarse_bound hb hd)

theorem moment_fine (hb : 2 < b) (hd : 0 < d) : inverseMoment b d ≤ sharp b d :=
  le_of_tendsto (G_limit (by linarith) hd) ((eventually_ge_atTop _).mono fun _ => fine_bound hb hd)

end Ohmic.Fock.Laplace
