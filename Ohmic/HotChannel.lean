module

public import Ohmic.HotForce
public import Ohmic.HotIdle
public import Ohmic.ChargedPath
public import Ohmic.SeamWork

/-! A single species is sufficient to force a path for either a pair source or a winding. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} {V E : Type} [Fintype E] [DecidableEq V]

def channelOf (s : Bool) (z : Current E) : Current E := fun e t => if t then z e s else 0

omit [Fintype E] [DecidableEq V] in
theorem relative_channel (s : Bool) (z : Current E) (e : E) :
    relative (channelOf s z) e = z e s := by simp [channelOf,relative]

omit [DecidableEq V] in
theorem channel_balance (s : Bool) (A : E → V → ℤ) (z : Current E) (v : V) (t : Bool) :
    balance A (channelOf s z) (v,t) = if t then balance A z (v,s) else 0 := by
  cases t <;> simp [balance,divergence,net,channelOf]

variable [Fintype V] {b : E → V × V} {d : V → ℕ} {x y : V} {l : ℕ}

theorem protected_sites (b : E → V × V) (s : Bool) (u : E → Stream B n) :
    protectedEdges b (channelOf s (flows u)) (sleeping (corners b) visits u) := by
  intro e he
  rw [relative_channel] at he
  have hs (v : V) (hv : v ∈ corners b e) : v ∉ sleeping (corners b) visits u := by
    intro h
    have ht : visits (u e) = 0 := (mem_filter.mp h).2 e (mem_filter.mpr ⟨mem_univ _,hv⟩)
    apply he
    simp [flows,(off_iff _).mp ht,off,flux,total,markCharge]
  exact ⟨hs _ (mem_corners.mpr (.inl rfl)),hs _ (mem_corners.mpr (.inr rfl))⟩

theorem source_path {q : V × Bool → ℤ} {s : Bool} (hq : ∀ v, q (v,s) = dip x y v)
    (hr : changes b 0 d) (hxy : d x + l ≤ d y) {u : E → Stream B n}
    (h : balance (flowCharge b) (flows u) + q = 0) :
    walk (ball (corners b)) l x (sleeping (corners b) visits u) := by
  apply open_walk (s:=true) (protected_sites b s u) _ hr hxy
  ext ⟨v,t⟩
  have hh := congrFun h (v,s)
  cases t <;> simp [channel_balance,one,hq v] at hh ⊢
  exact hh

end Ohmic.Phase.Clock.Dyson.Hot
