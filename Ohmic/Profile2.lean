module

public import Ohmic.Shells

/-! The logarithmic test profile with cutoff at the distance to the second source. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open QXY.Dipole

variable {n : ℕ}

def cutoff (d r : ℕ) := series (min r d)

theorem series_nn' (d : ℕ) : 0 ≤ series d :=
  sum_nonneg fun _ _ => by positivity

theorem log_le_series (d : ℕ) : Real.log (1+(d:ℝ)) ≤ series d := by
  induction d with
  | zero => simp [series]
  | succ k ih =>
    have h₁ : 0 < 1+(k:ℝ) := by positivity
    have h₂ : 0 < 1+((k:ℝ)+1) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne',show (1+((k:ℝ)+1))/(1+k)-1 = ((k:ℝ)+1)⁻¹ by
      field_simp; ring] at h
    rw [series,sum_range_succ,← series,Nat.cast_succ]
    linarith

theorem cutoff_step (d r : ℕ) :
    |cutoff d r - cutoff d (r+1)| ≤ 1 ∧
    (cutoff d r - cutoff d (r+1))^2 = shellCost d r := by
  unfold cutoff shellCost
  by_cases h : r < d
  · rw [min_eq_left h.le,min_eq_left h,ite_eq_left h]
    rw [show series (r+1) = series r + ((r:ℝ)+1)⁻¹ from sum_range_succ _ _,sub_add_cancel_left,
      abs_neg,abs_of_nonneg (by positivity),neg_sq]
    exact ⟨inv_le_one_of_one_le₀ (by simp),rfl⟩
  simp [min_eq_right (show d ≤ r by omega),min_eq_right (show d ≤ r+1 by omega),h]

theorem cutoff_near (d : ℕ) {r t : ℕ} (hr : t ≤ r+1 ∧ r ≤ t+1) :
    |cutoff d r - cutoff d t| ≤ 1 ∧
    (cutoff d r - cutoff d t)^2 ≤ shellCost d r + shellCost d t := by
  rcases show r = t ∨ t = r+1 ∨ r = t+1 by omega with rfl|rfl|rfl
  · simp [shell_nn]
  · exact ⟨(cutoff_step d r).1,(cutoff_step d r).2.trans_le (le_add_of_nonneg_right (shell_nn ..))⟩
  rw [abs_sub_comm,sub_sq_comm]
  exact ⟨(cutoff_step d t).1,(cutoff_step d t).2.trans_le (le_add_of_nonneg_left (shell_nn ..))⟩

def profile (x : Site n) (d : ℕ) (y : Site n) := cutoff d (R (y-x))

def gradient {V E : Type} (b : E → V × V) (f : V → ℝ) (e : E) := f (b e).1 - f (b e).2

def planeField (x : Site n) (d : ℕ) := gradient (Planar.steps n) (profile x d)

theorem plane_slope (x : Site n) (d : ℕ) (e : Bond n) :
    |planeField x d e| ≤ 1 ∧ (planeField x d e)^2 ≤
      shellCost d (R (e.1-x)) + shellCost d (R (tip e-x)) := by
  have h : tip e-x = e.1-x+step e.2 := by rw [tip,add_sub_right_comm]
  exact cutoff_near d (r:=R (e.1-x)) (t:=R (tip e-x)) (by rw [h]; exact R_step _ _)

theorem plane_cost (x : Site n) (d : ℕ) :
    squareCost (planeField x d) ≤ 32 * series d := by
  refine (sum_le_sum (s:=univ) fun e _ => (plane_slope x d e).2).trans ?_
  rw [Fintype.sum_prod_type_right]
  let g : Site n → ℝ := fun v => shellCost d (R v)
  have h (i : Bool) : (∑ v : Site n, (g (v-x) + g (tip (v,i)-x))) ≤ 16 * series d := by
    rw [sum_add_distrib,show (∑ v, g (v-x)) = ∑ v, g v from (Equiv.subRight x).sum_comp g,
      show (∑ v, g (tip (v,i)-x)) = ∑ v, g v from
        ((Equiv.addRight (step i)).trans (Equiv.subRight x)).sum_comp g]
    simpa only [g,show (16:ℝ) = 8+8 by norm_num,add_mul] using add_le_add
      (shell_sum n d) (shell_sum n d)
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
  norm_num
  ring

end Clock.Dyson

end Phase
end Ohmic
