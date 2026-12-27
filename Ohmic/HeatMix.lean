module

public import Ohmic.BoseMix

/-! Dilation of the full Ohmic measure on the positive frequency half-line. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory
open Set (Ioi)

variable {β w α : ℝ}

theorem scaled_kernel (hβ : 0 < β) (w s t : ℝ) :
    (∫ a, Bath.kernel a s t ∂Bath.ohmic α (β*w)) =
      β * ∫ a, Bath.kernel (β*a) s t ∂Bath.ohmic α w := by
  have h (v : ℝ) : Measurable (fun a : ℝ => ENNReal.ofReal (2*α*Real.exp (-(v⁻¹)*a))) := by
    fun_prop
  rw [Bath.ohmic,Bath.ohmic,
    integral_withDensity_eq_integral_toReal_smul (h _) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (h _) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let f (a : ℝ) := (ENNReal.ofReal (2*α*Real.exp (-((β*w)⁻¹)*a))).toReal *
    Bath.kernel a s t
  have he (a : ℝ) : (ENNReal.ofReal (2*α*Real.exp (-(w⁻¹)*a))).toReal •
      Bath.kernel (β*a) s t = f (β*a) := by
    unfold f
    rw [smul_eq_mul,show -((β*w)⁻¹)*(β*a) = -(w⁻¹)*a by
      rw [mul_inv_rev]; field_simp]
  simp only [he]
  change (∫ a in Ioi (0:ℝ), f a) = β * ∫ a in Ioi (0:ℝ), f (β*a)
  rw [integral_comp_mul_left_Ioi f 0 hβ,mul_zero,smul_eq_mul,mul_inv_cancel_left₀ hβ.ne']

theorem scaled_mix (hβ : 0 < β) (ha : 0 ≤ α) (hw : 0 < w) {f : ℝ × ℝ → ℝ} (hf : BM f) :
    (∫ p, f p ∂Bath.mix 1 (Bath.ohmic α (β*w))) =
      β * ∫ p, f p ∂Bath.mix β (Bath.ohmic α w) := by
  let _ : IsFiniteMeasure (Bath.ohmic α w) :=
    ⟨by rw [Bath.ohmic_mass ha hw]; exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (Bath.ohmic α (β*w)) :=
    ⟨by rw [Bath.ohmic_mass ha (mul_pos hβ hw)]; exact ENNReal.ofReal_lt_top⟩
  rw [mix_formula _ hf,mix_general β _ hf]
  simp only [scaled_kernel hβ,mul_assoc,integral_const_mul]

end Micro

end Clock.Dyson

end Phase
end Ohmic
