module

public import Ohmic.MomentEnvelope

/-! Cutoff removal for inverse energy and inverse energy squared. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Laplace

open Classical

open Real

variable {b d t : ℝ}

theorem integrate_limit (hb : 1 < b) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun s => f s * weight b s) (Ioi (0:ℝ))) :
    (∀ d : ℝ, 0 < d → IntegrableOn (fun s => f s * G b d s) (Ioi (0:ℝ))) ∧
    Tendsto (fun d => ∫ s in Ioi (0:ℝ), f s * G b d s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0:ℝ), f s * weight b s)) := by
  have hb' : 0 < b := by linarith
  let μ := volume.restrict (Ioi (0:ℝ))
  let C := exp (b*log (1+b))
  have h (d : ℝ) (hd : 0 < d) :
      ∀ᵐ s ∂μ, ‖f s * G b d s‖ ≤ C * ‖f s * weight b s‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    have hs' := (mem_Ioi.mp hs).le
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (G_nn hb'.le hd hs'),
      Real.norm_of_nonneg (weight_pos b s).le,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (G_majorant hb'.le hd hs') (norm_nonneg _)
  have hm (d : ℝ) (hd : 0 < d) : AEStronglyMeasurable (fun s => f s * G b d s) μ :=
    hf.aestronglyMeasurable.mul (G_int hb hd).aestronglyMeasurable
  have hi' : Integrable (fun s => C * ‖f s * weight b s‖) μ := hi.norm.const_mul C
  refine ⟨fun d hd => hi'.mono' (hm d hd) (h d hd), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi' ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact hm d hd
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact h d hd
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    exact (G_at_zero hb' (mem_Ioi.mp hs).le).const_mul (f s)

theorem first_limit (hb : 1 < b) :
    Tendsto (inverseMoment b) (𝓝[>] 0) (𝓝 (1/(b-1))) := by
  have h := (integrate_limit hb (f:=fun _ => 1) measurable_const (by simpa using weight_int hb)).2
  simp only [one_mul,weight_value hb] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (moment_eq _ hd).symm

def inverseSquare (b d : ℝ) :=
  ∫ s in Ioi (0:ℝ), s * (q b d * (exp (b * R d s) - 1))

theorem second_limit (hb : 2 < b) :
    (∀ d : ℝ, 0 < d → IntegrableOn (fun s => s * (q b d * (exp (b * R d s) - 1))) (Ioi (0:ℝ))) ∧
    Tendsto (inverseSquare b) (𝓝[>] 0) (𝓝 (1/((b-1)*(b-2)))) := by
  obtain ⟨hi,he⟩ := weight_time hb
  obtain ⟨ha,hl⟩ := integrate_limit (by linarith) (f:=fun s => s) measurable_id hi
  rw [he] at hl
  have eq (d : ℝ) (hd : 0 < d) : EqOn (fun s => s * G b d s)
      (fun s => s * (q b d * (exp (b * R d s) - 1))) (Ioi (0:ℝ)) :=
    fun s hs => congrArg (s * ·) (G_eq hd (mem_Ioi.mp hs).le b)
  refine ⟨fun d hd => (ha d hd).congr_fun (eq d hd) measurableSet_Ioi, hl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact setIntegral_congr_fun measurableSet_Ioi (eq d hd)

end Ohmic.Fock.Laplace
