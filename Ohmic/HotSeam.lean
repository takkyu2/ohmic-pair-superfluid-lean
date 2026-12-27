module

public import Ohmic.HotChannel

/-! Every nonzero common or counterflow winding forces a long path on the complement of the seam. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} {E V : Type} [Fintype E]

theorem detect {s : Bool} {a : E → ℤ} {z : Current E} (h : W s a z ≠ 0) :
    ∃ t : Bool, opposite a (channelOf t z) ≠ 0 := by
  by_contra! he
  have ht (t : Bool) : tally a (fun e => z e t) = 0 := by
    simpa [opposite_eq,tally,relative_channel] using he t
  apply h
  cases s <;> simp [W,wind_true,wind_false,together,opposite,ht]

variable [Fintype V] [DecidableEq V] {b : E → V × V} {d : V → ℕ} {a : E → ℤ} {l : ℕ}

theorem seam_path (hr : changes b a d) (hc : crossCut b a d (l+1)) {u : E → Stream B n}
    (h : balance (flowCharge b) (flows u) = 0) {s : Bool} (hw : W s a (flows u) ≠ 0) :
    ∃ v ∈ univ, walk (ball (corners b)) (l+1) v (sleeping (corners b) visits u) := by
  obtain ⟨t,ht⟩ := detect hw
  refine winding_walk (protected_sites b t u) ?_ ht hr hc
  ext ⟨v,c⟩
  simp [channel_balance,h]

end Ohmic.Phase.Clock.Dyson.Hot
