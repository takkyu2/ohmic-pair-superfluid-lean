module

public import Ohmic.HotEvent

/-! Both winding variances at finite time mesh. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {m : Matter} {b : E → V × V} {a : E → ℤ} {d : V → ℕ} {l n : ℕ} {x y : V}

omit [DecidableEq E] in
theorem payoff (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hc : crossCut b a d (l+1)) (s : Bool) (u : m.History E n) :
    m.weight (corners b) (flowCharge b) u *
      closed (flowCharge b) (fun z => W s a z ^ 2) (flows u) ≤
    scaleBy V m n * ((Fintype.card V:ℝ) *
      ∑ i : V, stateWeight (bare m.b m.J) (extra (corners b) (flowCharge b) m i) u *
        bit (W s a (flows u) ≠ 0)) := by
  simp only [closed,extra_weight,mul_sum,mul_left_comm (scaleBy ..) (Fintype.card V:ℝ),
    ← mul_assoc (scaleBy ..),scaled h.1,closed_iff]
  rw [← mul_assoc]
  have hn := mul_nonneg (m.nonnegative (corners b) (flowCharge b) h.1 u)
    (bit_nn (balance (flowCharge b) (flows u) = 0))
  by_cases he : W s a (flows u) = 0
  · simp [he,bit]
  simp only [bit_true he,mul_one,← mul_sum]
  rw [mul_left_comm (Fintype.card V:ℝ)]
  exact mul_le_mul_of_nonneg_left (wind_square hc u s hw.ends) hn

theorem finite_variance (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hr : changes b a d) (hc : crossCut b a d (l+1)) (s : Bool) (n : ℕ) :
    finiteSum (corners b) (flowCharge b) m n (closed (flowCharge b) (fun z => W s a z ^ 2)) ≤
    2*(Fintype.card V:ℝ)^3*(1/2:ℝ)^(l+1)*finiteSum (corners b) (flowCharge b) m n
      (fun z => bit (balance (flowCharge b) z = 0)) := by
  rw [← closed_mass h.1]
  have hh := sum_le_card_nsmul univ _ _ (fun v _ => weighted_event h hw hr hc v s n)
  rw [card_univ,nsmul_eq_mul] at hh
  refine le_trans (sum_le_sum fun u _ => payoff h hw hc s u) ?_
  rw [← mul_sum,← mul_sum,sum_comm]
  have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))) (scale_pos h.1 V n).le
  exact hh'.trans_eq (by ring)

end Ohmic.Phase.Clock.Dyson.Hot
