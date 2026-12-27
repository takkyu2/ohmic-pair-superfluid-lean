module

public import Ohmic.WellWindow

/-! Reserve half of the static cost for a one-sided interval of inverse temperatures. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

def scale (d : Well) (β : ℝ) : Well := ⟨d.ν,β*d.γ,β*d.U⟩

def spare (d : Well) : Well := {d with U := d.U/2}

variable {D : ℕ} {v η β : ℝ} {d : Well}

theorem Proper.spare (h : d.Proper) : d.spare.Proper := by
  refine ⟨h.room,h.warm,half_pos h.repels,?_⟩
  change d.U/2 * (d.ν:ℝ)^2 < d.γ
  linarith [h.warm,h.small]

theorem Proper.scale (h : d.Proper) (hb : 0 < β) : (d.scale β).Proper := by
  refine ⟨h.room,mul_pos hb h.warm,mul_pos hb h.repels,?_⟩
  change β*d.U * (d.ν:ℝ)^2 < β*d.γ
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left h.small hb

theorem denom_le_scaled (h : d.Proper) (hb : 1 ≤ β) : denom (β*d.γ) ≤ denom d.γ := by
  have hp := h.warm
  have hβ := zero_lt_one.trans_le hb
  apply (upper_sum (mul_pos hβ hp)).tsum_le_tsum _ (upper_sum hp)
  intro i
  rw [upper,upper,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hb) (sq_nonneg _)

def subtotal (H D : ℕ) (v : ℝ) (d : Well) (β : ℝ) :=
  (∑ i ∈ range H, upper (β*d.γ) (i+(D+2)))^2 * Real.exp (-(β*d.spare.U * (d.ν:ℝ)^2)) * v^2

theorem sub_cont (H D : ℕ) (v : ℝ) (d : Well) : Continuous (subtotal H D v d) := by
  unfold subtotal upper
  fun_prop

theorem Window.margin (h : d.Window D v η) :
    ∀ᶠ β in 𝓝[≥] (1:ℝ), (d.spare.scale β).Window D v η := by
  obtain ⟨H,hH,hν,h₀⟩ := h.enough
  have he : ∀ᶠ β in 𝓝[≥] (1:ℝ), η * denom d.γ^2 ≤ subtotal H D v d β := by
    by_cases hh : 0 < η
    · have hpos : 0 < η * denom d.γ^2 := mul_pos hh (pow_pos (denom_pos h.proper.warm) _)
      have hn : 0 < (d.ν:ℝ) := Nat.cast_pos.mpr h.proper.pos
      have hd : 0 < d.U := h.proper.repels
      have hp : 0 < (∑ i ∈ range H, upper d.γ (i+(D+2)))^2 * v^2 := by
        have he := hpos.trans_le h₀
        rw [mul_right_comm] at he
        exact pos_of_mul_pos_left he (Real.exp_pos _).le
      have hx : η * denom d.γ^2 < subtotal H D v d 1 := by
        simp only [subtotal,spare,one_mul]
        apply h₀.trans_lt
        rw [mul_right_comm,mul_right_comm _ (Real.exp _) (v^2)]
        apply mul_lt_mul_of_pos_left _ hp
        rw [Real.exp_lt_exp,neg_lt_neg_iff]
        exact mul_lt_mul_of_pos_right (half_lt_self hd) (by positivity)
      exact ((sub_cont H D v d).continuousWithinAt.eventually
        (lt_mem_nhds hx)).mono fun _ hb => hb.le
    exact .of_forall fun _ => (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh)
      (sq_nonneg _)).trans (by unfold subtotal; positivity)
  filter_upwards [he,self_mem_nhdsWithin] with β he' hβ
  have hb : 1 ≤ β := hβ
  refine ⟨h.proper.spare.scale (zero_lt_one.trans_le hb),h.vpos,h.vle,H,hH,hν,?_⟩
  change η * denom (β*d.γ)^2 ≤ subtotal H D v d β
  rcases le_total η 0 with hη|hη
  · exact (mul_nonpos_of_nonpos_of_nonneg hη (sq_nonneg _)).trans (by unfold subtotal; positivity)
  have hp := h.proper.warm
  have hb' := zero_lt_one.trans_le hb
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (denom_pos (mul_pos hb' hp)).le
    (denom_le_scaled h.proper hb) _) hη).trans he'

end Well

end Clock

end Phase
end Ohmic
