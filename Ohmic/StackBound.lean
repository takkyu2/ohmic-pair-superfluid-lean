module

public import Ohmic.SheetPrice

/-! A stack of L planes forces an order-L common winding variance in the microscopic model. -/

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

theorem cancel_prices {L : ℕ} (hL : 0 < L) {x y t u p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : p * y ≤ u)
    (h : x * ((L:ℝ) * y^(L-1) * (u * 4)) ≤ y^L * (x * t)) :
    (L:ℝ) * (4*p) ≤ t := by
  apply le_of_mul_le_mul_left _ (show 0 < y^L * x by positivity)
  have he : y^(L-1)*y = y^L := by rw [← pow_succ,Nat.sub_add_cancel hL]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (show (0:ℝ) ≤ 4 by norm_num)) (show 0 ≤ x * (L * y^(L-1)) by positivity)
  calc
    _ = x * (L * y^(L-1)) * ((p*y)*4) := by
      conv_lhs => rw [← he]
      ring
    _ ≤ _ := hh
    _ = x * ((L:ℝ) * y^(L-1) * (u * 4)) := by ring
    _ ≤ _ := h
    _ = _ := by ring

def floorTwist := 4 * (reward 8 / 6)

theorem floorTwist_pos : 0 < floorTwist :=
  mul_pos (by norm_num) (div_pos (reward_pos _) (by norm_num))

variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {n : ℕ} {b : E → V × V} {a : E → ℤ}
    {H : E → Finset V} {m : Matter} {c : Scheme m} {q : ℝ}

theorem Stack.lower (S : Stack I n b a) (hc : c.works q) (hw : Wires H (flowCharge b)) :
    (Fintype.card I:ℝ) * floorTwist ≤ msq H (flowCharge b) m true a := by
  let L := Fintype.card I
  have hx := Z_pos H (flowCharge b) hc.proper
  have hy := partition_pos c.s.wt (c.s.heavy _) (planeA n)
  have hp := Planar.seam_lower c.s.good n S.dir
  have ht := twist_mass H (flowCharge b) hc.proper a
  have hu := twist_curvature H (flowCharge b) hc.proper a
  have hv := ((sheet_shift c.s n S.dir).pow (L-1)).const_mul (L:ℝ)
  refine cancel_prices Fintype.card_pos hx hy hp ?_
  refine le_of_tendsto_of_tendsto (ht.mul (hv.mul (sheet_cap c.s n S.dir)))
    (((sheet_mass c.s n S.dir).pow L).mul hu) ?_
  filter_upwards [hc.2.2,eventually_gt_atTop 0,ht.eventually (lt_mem_nhds hx)] with k hk hk' h₀
  have hcmp : point (twisted H (flowCharge b) m a k) 0 * loss (S.action c.s k) ≤
      point (S.action c.s k) 0 * loss (twisted H (flowCharge b) m a k) :=
    compare_loss hc hw a S.inj hk' hk
  rw [S.stacked_point] at hcmp
  exact (mul_le_mul_of_nonneg_left (S.price c.s hk') h₀.le).trans hcmp

end Clock.Dyson

end Phase
end Ohmic
