module

public import Ohmic.CappedLoss

/-! Use a fixed angular deficit on the stack before taking the spatial mesh limit. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

theorem power_gap {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (L : ℕ) :
    (L:ℝ) * y^(L-1) * (x-y) ≤ x^L-y^L := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)
  rw [← nsmul_eq_mul,← card_range L,← sum_const,card_range]
  refine sum_le_sum fun i hi => ?_
  have he : L - 1 = i + (L-1-i) := by have := mem_range.mp hi; omega
  conv_lhs => rw [he,pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy i) (pow_nonneg hy _)

def sheetCap (s : Scale) (n : ℕ) (d : Bool) (k : ℕ) :=
  ∑' j, capped s.w (fun e => duo (planeA n e)) (Planar.crossing n d) k j

theorem sheet_positive (s : Scale) (n : ℕ) (d : Bool) (k : ℕ) (u : Mesh k) :
    0 < point (sheet s n d k) u :=
  by
    let _ : Fintype (Site n × Bool → Mesh k) := meshAngles _ _
    exact mean_pos fun _ => prod_pos fun _ _ => s.positive _ _

theorem sheet_mass (s : Scale) (n : ℕ) (d : Bool) :
    Tendsto (fun k => point (sheet s n d k) 0) atTop (𝓝 (partition s.w (planeA n))) := by
  rw [← duo_partition s.w (planeA n)]
  exact cut_mass s.wt s.sym _ (Planar.crossing n d)

theorem sheet_shift (s : Scale) (n : ℕ) (d : Bool) :
    Tendsto (fun k => point (sheet s n d k) 1) atTop (𝓝 (partition s.w (planeA n))) := by
  have ht := point_limit (current_weight s.wt)
    (cut_expansion s.wt s.sym (fun e => duo (planeA n e)) (Planar.crossing n d))
  rw [← duo_partition s.w (planeA n)]
  simpa only [partition,atCharge,add_zero,closedMass,sheet] using ht

theorem sheet_cap (s : Scale) (n : ℕ) (d : Bool) :
    Tendsto (sheetCap s n d) atTop
      (𝓝 (Planar.wound s.w (planeA n) (Planar.crossing n d) * 4)) := by
  rw [← duo_winding s.w (planeA n)]
  exact cap_limit _ _ s.wt

variable {E V I : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {a : E → ℤ} {b : E → V × V} {k n : ℕ}

theorem Stack.price (S : Stack I n b a) (s : Scale) (hk : 0 < k) :
    (Fintype.card I:ℝ) * (point (sheet s n S.dir k) 1)^(Fintype.card I-1) *
      sheetCap s n S.dir k ≤ loss (S.action s k) := by
  have hy := sheet_positive s n S.dir k 1
  have he := cut_expansion s.wt s.sym (fun e => duo (planeA n e)) (Planar.crossing n S.dir) k
  have hx : point (sheet s n S.dir k) 1 ≤ point (sheet s n S.dir k) 0 :=
    point_le (current_weight s.wt) he hk
  have hh : sheetCap s n S.dir k ≤ loss (sheet s n S.dir k) := cap_under _ _ s.wt s.sym hk
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [loss,loss,S.stacked_point,S.stacked_point,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (power_gap hy.le hx _) (increment_pos hk).le

end Clock.Dyson

end Phase
end Ohmic
