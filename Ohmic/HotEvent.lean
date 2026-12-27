module

public import Ohmic.HotSquare
public import Ohmic.HotExtra

/-! A bound for a winding event under each of the tilted finite ensembles. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {m : Matter} {b : E → V × V} {a : E → ℤ} {d : V → ℕ} {l n : ℕ} {x y : V}

theorem full_card (l : ℕ) (V : Type) [Fintype V] (s : ℝ) :
    (Fintype.card V:ℝ)*((1/2:ℝ)^(l+1)*(2*s)) =
      2*Fintype.card V * (1/2:ℝ)^(l+1)*s := by ring

omit [DecidableEq E] in
theorem eligible {H : E → Finset V} {A : E → V → ℤ} {u : m.History E n} {v : V}
    (h : m.Proper) (he : stateWeight (bare m.b m.J) (extra H A m v) u ≠ 0) :
    balance A (flows u) = 0 := by
  by_contra h₁
  rw [extra_weight] at he
  have hh := mul_ne_zero (scale_pos h V n).ne' (left_ne_zero_of_mul he)
  rw [scaled h,closed_iff,bit_false h₁,mul_zero] at hh
  exact hh rfl

theorem weighted_event (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hr : changes b a d) (hc : crossCut b a d (l+1)) (v : V) (s : Bool) (n : ℕ) :
    track (bare m.b m.J) (extra (n:=n) (corners b) (flowCharge b) m v)
      (fun u => W s a (flows u) ≠ 0) ≤
    2*Fintype.card V * (1/2:ℝ)^(l+1) *
      part (bare m.b m.J) (rule (n:=n) (corners b) (flowCharge b) m ∅) := by
  refine (wherever (is_small h hw n) (extra_modest h hw v n) (l+1)
    (fun _ he hh => seam_path hr hc (eligible h.1 he) hh)).trans ?_
  rw [← full_card]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (extra_part h hw v n)
    (by positivity)) (by positivity)

end Ohmic.Phase.Clock.Dyson.Hot
