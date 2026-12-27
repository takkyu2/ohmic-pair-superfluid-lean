module

public import Ohmic.LevelMix

/-! The continuum logarithm is absolutely integrable without any frequency moment. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {a : ℝ} {r : ℝ → ℝ}

def modes (β : ℝ) (r : ℝ → ℝ) (A : ℝ → ℝ → ℕ → ℕ → ℝ) :=
  ∀ ω : ℝ, 0 < ω → solves (β*ω) (fun t => r t / √ω) (A ω)

def logRatio (β : ℝ) (A : ℝ → ℝ → ℕ → ℕ → ℝ) (ω : ℝ) :=
  Real.log ((1-exp (-(β*ω))) * ∑' n, A ω 1 n n)

theorem one_log {β ω : ℝ} (hb : 0 < β) (hw : 0 < ω) (hr : BM r)
    {A : ℝ → ℝ → ℕ → ℕ → ℝ} (hA : modes β r A) :
    logRatio β A ω = -(β/2) * action (β*ω) r := by
  have hp := mul_pos hb hw
  have hq : 0 < 1-exp (-(β*ω)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp))
  rw [logRatio,(sum_trace hp (scaled hr ω) (hA ω hw)).tsum_eq,
    mul_div_cancel₀ _ hq.ne',log_exp,rescale _ _ hw]
  field_simp

theorem continuum {β : ℝ} (hb : 0 < β) (hr : BM r)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ ω ∂ρ, 0 < ω) :
    (∃ A, modes β r A) ∧ ∀ A, modes β r A → Integrable (logRatio β A) ρ ∧
      (∫ ω, logRatio β A ω ∂ρ) = -(β/2) * ∫ p, (r p.1-r p.2)^2 ∂mix β ρ := by
  refine ⟨⟨fun ω => column (β*ω) (fun t => r t / √ω),
    fun ω _ => solution _ (scaled hr ω)⟩,fun A hA => ?_⟩
  have he : logRatio β A =ᵐ[ρ] (fun ω => -(β/2) * action (β*ω) r) :=
    hp.mono fun _ hw => one_log hb hw hr hA
  obtain ⟨hi,hv⟩ := mix_action β ρ hr
  refine ⟨(hi.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_const_mul,hv]

end Ohmic.Level
