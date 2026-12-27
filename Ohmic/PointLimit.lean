module

public import Ohmic.MeshLoss

/-! Twisted slice convergence and the exact microscopic winding curvature of the refining mesh. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {A I : Type} [Fintype I] {w : A → ℝ} {D : A → I → ℤ} {μ : A → ℤ}
    {p : (k : ℕ) → Extended I k → ℝ}

theorem point_limit (h : Weight w)
    (he : ∀ k, Expansion (p k) w (fun a => withCut k (D a) (μ a))) :
    Tendsto (fun k => point (p k) 1) atTop (𝓝 (closedMass w D)) := by
  simp only [fun k => (project_point h (he k) 1).tsum_eq.symm,closedMass]
  refine tendsto_tsum_of_dominated_convergence h.sum (fun a => ?_) ?_
  · simpa only [scope,mul_one] using
      (((scope_limit (D a)).const_mul (w a)).mul (wave_limit (μ a)))
  exact .of_forall fun k a => by
    rw [scope,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (h.nn a) (bit_nn _))]
    exact (mul_le_of_le_one_right (mul_nonneg (h.nn _) (bit_nn _)) (cs_abs _ _)).trans
      (mul_le_of_le_one_right (h.nn _) (bit_le _))

theorem loss_limit (h : Weight w)
    (he : ∀ k, Expansion (p k) w (fun a => withCut k (D a) (μ a)))
    (hμ : Summable (fun a => w a * (μ a:ℝ)^2)) :
    Tendsto (fun k => loss (p k)) atTop (𝓝 (∑' a, w a * bit (D a = 0) * (μ a:ℝ)^2)) := by
  have hh : ∀ᶠ k : ℕ in atTop, ∀ a, ‖spectrum w D μ k a‖ ≤ w a * (μ a:ℝ)^2 :=
    .of_forall fun k a => by
      rw [Real.norm_of_nonneg (spectrum_nn h D μ k a)]
      exact mul_le_mul (mul_le_of_le_one_right (h.nn _) (bit_le _))
        (chord_le ..) (chord_nn ..) (h.nn _)
  refine (tendsto_tsum_of_dominated_convergence hμ (spectrum_limit w D μ) hh).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (loss_sum h (he k) hk).tsum_eq

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (B : E → V → ℤ) {m : Matter}

theorem twist_curvature (hm : m.Proper) (a : E → ℤ) :
    Tendsto (fun k => loss (twisted H B m a k)) atTop
      (𝓝 (Z H B m * msq H B m true a)) := by
  have hW := (W_test true a).sq.sum H B hm
  have ht := loss_limit (p_weight H B hm) (twisted_expansion H B hm a)
    (by simpa only [W,wind_true] using hW)
  rw [msq,expect,mul_div_cancel₀ _ (Z_pos H B hm).ne']
  simpa only [W,wind_true,thermal,closed,D,mul_assoc] using ht

theorem twist_mass (hm : m.Proper) (a : E → ℤ) :
    Tendsto (fun k => point (twisted H B m a k) 0) atTop (𝓝 (Z H B m)) :=
  choose_zero (p_weight H B hm) (twisted_expansion H B hm a)

end Clock.Dyson

end Phase
end Ohmic
