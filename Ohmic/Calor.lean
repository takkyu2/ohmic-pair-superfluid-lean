module

public import Ohmic.TriangleSum
public import Ohmic.PulseChar
public import Ohmic.Device

/-! The effective pair temperature from two ordinary single hops, with explicit finite-mesh error. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {b n : ℕ} {C J a B : ℝ}

def jump (b n : ℕ) (J : ℝ) := rate (strong b) (bins b) J n

def cooling (b n : ℕ) (a : ℝ) := (2 * (a * strong b ^ 2)) * cell (bins b) n

def effective (b n : ℕ) (J a : ℝ) :=
  2 * (bins b : ℝ) * geom (jump b n J) (cooling b n a) n

theorem jump_eq (b n : ℕ) (J : ℝ) :
    jump b n J = rate (strength b) (bins b) (4*J) n := by
  unfold jump strong rate
  ring

theorem strong_pos (hb : 0 < b) : 0 < strong b := by unfold strong strength; positivity

theorem bins_pos (hb : 0 < b) : 0 < (bins b:ℝ) := by rw [cast_bins]; positivity

theorem cooling_pos (hb : 0 < b) (ha : 0 < a) (n : ℕ) : 0 < cooling b n a := by
  have := strong_pos hb
  have := cell_pos (bins_pos hb) n
  unfold cooling
  positivity

theorem jump_pos (hb : 0 < b) (hj : 0 < J) (n : ℕ) : 0 < jump b n J := by
  have := strong_pos hb
  have := cell_pos (bins_pos hb) n
  unfold jump rate
  positivity

theorem effective_eq (hb : 0 < b) (ha : 0 < a) (n : ℕ) (J : ℝ) :
    effective b n J a = J^2/a * (cooling b n a * triangleCost (cooling b n a) n / (n+1)) := by
  have := bins_pos hb
  rw [effective,geom_eq]
  generalize triangleCost (cooling b n a) n = z
  unfold cooling jump rate cell
  field_simp

theorem effective_upper (hb : 0 < b) (ha : 0 < a) (n : ℕ) (J : ℝ) :
    effective b n J a ≤ J^2/a := by
  rw [effective_eq hb ha]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr ((triangle_upper ..).trans (by linarith)))

theorem effective_lower (hb : 0 < b) (ha : 0 < a) (n : ℕ) (J : ℝ) :
    J^2/a * (1 - cooling b n a - 2/(n+1:ℝ) - (bins b:ℝ)/(2*a*strong b^2)) ≤
      effective b n J a := by
  rw [effective_eq hb ha]
  have hp := cooling_pos hb ha n
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have he : (bins b:ℝ)/(2*a*strong b^2) * (n+1) = 1 / cooling b n a := by
    have := bins_pos hb
    have := strong_pos hb
    unfold cooling cell
    field_simp
  refine le_trans ?_ (triangle_lower hp n)
  rw [sub_mul,he,sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem refine_limit : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem cooling_limit (b : ℕ) (a : ℝ) : Tendsto (fun n => cooling b n a) atTop (𝓝 0) := by
  have hv := refine_limit.const_mul (2 * (a * strong b^2) * (bins b:ℝ)⁻¹)
  simpa [cooling,cell,mul_assoc,mul_comm,mul_left_comm] using hv

theorem boundary_limit (a : ℝ) :
    Tendsto (fun b : ℕ => (bins b:ℝ)/(2*a*strong b^2)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 6
  have h' := h.const_mul ((32*a)⁻¹)
  rw [zero_pow (by decide),mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  change (32*a)⁻¹*((b:ℝ)⁻¹)^6 = _
  rw [cast_bins]
  unfold strong strength
  by_cases ha : a = 0
  · simp [ha]
  field_simp
  ring

theorem effective_event {t : ℝ} (ha : 0 < a) (ht : t < J^2/a) :
    ∀ᶠ b in atTop, ∀ᶠ n in atTop, t ≤ effective b n J a := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (boundary_limit a)
  have h₁ := h.const_mul (J^2/a)
  rw [sub_zero,mul_one] at h₁
  filter_upwards [h₁.eventually (lt_mem_nhds ht),eventually_gt_atTop 0] with b h₂ hb
  have h₃ := ((((tendsto_const_nhds (x:=(1:ℝ))).sub (cooling_limit b a)).sub
      (refine_limit.const_mul 2)).sub_const ((bins b:ℝ)/(2*a*strong b^2))).const_mul (J^2/a)
  rw [sub_zero,mul_zero,sub_zero] at h₃
  filter_upwards [h₃.eventually (lt_mem_nhds h₂)] with n hn
  refine le_trans ?_ (effective_lower hb ha n J)
  exact le_of_lt (by simpa only [div_eq_mul_inv] using hn)

theorem tune (hb : 0 < b) (hj : 0 < J) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (hh : t ≤ effective b n J a) :
    ∃ j ∈ Set.Icc (0:ℝ) J, effective b n j a = t := by
  have hc : Continuous (fun z => effective b n z a) := by
    simp only [effective_eq hb ha]
    fun_prop
  have hz : effective b n 0 a = 0 := by simp [effective_eq hb ha]
  exact intermediate_value_Icc hj.le hc.continuousOn (show t ∈ Set.Icc (effective b n 0 a)
    (effective b n J a) from ⟨by rw [hz]; exact ht.le,hh⟩)

theorem tune_event {t : ℝ} (ht : 0 < t) (hj : 0 < J) (ha : 0 < a) (hh : t < J^2/a) :
    ∀ᶠ b in atTop, ∀ᶠ n in atTop, ∃ j ∈ Set.Icc (0:ℝ) J, effective b n j a = t := by
  filter_upwards [effective_event ha hh,eventually_gt_atTop 0] with b h hb
  exact h.mono fun n h' => tune hb hj ha ht h'

theorem mass_upper (hb : 0 < b) (ha : 0 < a) (n : ℕ) (J : ℝ) :
    ∑ y : Stream (bins b) n, pulses (jump b n J) (cooling b n a) y ≤
      Real.exp (4*J^2/a) := by
  rw [pulses_mass]
  refine le_trans (pow_le_pow_left₀ (by
    have := geom_nn (jump b n J) (cooling b n a) n
    positivity)
    (show 1 + 8*geom (jump b n J) (cooling b n a) n ≤ Real.exp (8*geom (jump b n J)
      (cooling b n a) n) by rw [add_comm]; exact Real.add_one_le_exp _) _) ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have h := effective_upper hb ha n J
  unfold effective at h
  rw [mul_div_assoc]
  linarith only [h]

end Clock

end Phase
end Ohmic
