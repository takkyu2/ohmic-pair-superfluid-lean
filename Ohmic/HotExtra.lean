module

public import Ohmic.HotClock

/-! Tilt only one vertex at a time. This pays for the winding moment without a volume exponential. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {A : E → V → ℤ} {H : E → Finset V} {m : Matter}

def extra (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (i v : V)
    (x : m.History E n) :=
  rule H A m ∅ v x * if v = i then 16 ^ count H visits v x else 1

omit [DecidableEq E] in
theorem extra_modest (h : warm m) (hw : Wires H A) (i : V) (n : ℕ) :
    Modest H visits 4 (extra (n:=n) H A m i) := by
  have hh := rule_modest h hw ∅ n
  refine ⟨fun v x y he => ?_,fun v x hx => ?_,fun v x => ?_,fun v x => ?_⟩
  · rw [extra,extra,hh.uses v x y he,count_uses H visits v x y he]
  · simp [extra,hh.unit _ _ hx,count_zero.mpr hx]
  · rw [extra]
    exact mul_nonneg (hh.nn v x) (by split <;> positivity)
  rw [extra]
  split
  · exact mul_le_mul_of_nonneg_right (rule_bound h H A ∅ v x).2 (by positivity)
  rw [mul_one]
  exact hh.bound v x

variable [Fintype V]

omit [DecidableEq E] in
theorem extra_weight (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (i : V)
    (x : m.History E n) :
    stateWeight (bare m.b m.J) (extra H A m i) x =
      stateWeight (bare m.b m.J) (rule H A m ∅) x * 16 ^ count H visits i x := by
  simp only [stateWeight,extra,prod_mul_distrib,mul_assoc]
  simp

theorem extra_part (h : warm m) (hw : Wires H A) (i : V) (n : ℕ) :
    part (bare m.b m.J) (extra (n:=n) H A m i) ≤
      2 * part (bare m.b m.J) (rule (n:=n) H A m ∅) := by
  refine (is_small h hw n).compare (extra_modest h hw i n).weaken
    (rule_modest h hw ∅ n).weaken (v:=i) fun j hj => ?_
  funext x
  simp [extra,hj]

end Ohmic.Phase.Clock.Dyson.Hot
