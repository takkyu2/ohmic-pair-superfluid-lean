module

public import Ohmic.HotVariance
public import Ohmic.BoseLaw

/-! Pass the second moment through the time limit and normalize before increasing the volume. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {m : Matter} {b : E → V × V} {a : E → ℤ} {d : V → ℕ} {l n : ℕ} {x y : V}

open Micro

theorem continuous_variance (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hr : changes b a d) (hc : crossCut b a d (l+1)) (s : Bool) :
    variance (corners b) (flowCharge b) m s a ≤
      2*(Fintype.card V:ℝ)^3*(1/2:ℝ)^(l+1) := by
  rw [variance,mean_eq _ _ hw h.1,expect,div_le_iff₀ (Z_pos _ _ h.1)]
  exact le_of_tendsto_of_tendsto
    (clock_limit _ _ h.1 ((W_test s a).sq.closed_test (flowCharge b)))
    ((clock_limit _ _ h.1 (observable.mask (fun z => balance (flowCharge b) z = 0))).const_mul _)
    (.of_forall fun _ => finite_variance h hw hr hc s _)

theorem hot_bound (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hr : changes b a d) (hc : crossCut b a d (n+3)) (s : Bool)
    {D : ℕ} (hv : Fintype.card V = QXY.side n ^ D) :
    modulus (corners b) (flowCharge b) m n s a ∈ Set.Icc 0 (2*rateBox (2+2*D) n) := by
  refine ⟨?_,?_⟩
  · rw [modulus_eq _ _ hw h.1]
    exact stiffness_nn _ _ h.1 _ _ _
  rw [modulus]
  refine le_trans (mul_le_mul_of_nonneg_left (continuous_variance h hw hr hc s)
    (by positivity)) ?_
  have hp : (0:ℝ) < QXY.side n := by unfold QXY.side; positivity
  rw [hv,Nat.cast_pow,rateBox,pow_add (QXY.side n : ℝ),Nat.mul_comm 2 D,
    pow_mul (QXY.side n : ℝ)]
  exact le_of_eq (by field_simp)

end Ohmic.Phase.Clock.Dyson.Hot
