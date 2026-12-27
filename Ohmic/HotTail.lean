module

public import Ohmic.HotDecay

/-! Sum the two geometric tails on each periodic coordinate. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {n : ℕ}

theorem geometric {f : Coord n → ℕ} (h : Function.Injective f) :
    ∑ z, (1/2:ℝ) ^ f z ≤ 2 := by
  have hs := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hh := hs.sum_le_tsum (univ.image f) fun _ _ => by positivity
  rw [sum_image h.injOn,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
  norm_num at hh ⊢
  exact hh

def backIndex (z : Coord n) := QXY.side n - z.val - 1

theorem back_inj : Function.Injective (backIndex (n:=n)) := by
  intro x y h
  have := x.val_lt
  have := y.val_lt
  apply ZMod.val_injective
  unfold backIndex at h
  omega

def radial (x y : Coord n) := (1/2:ℝ) ^ rad (y-x)

theorem radial_bound (x : Coord n) : ∑ y, radial x y ≤ 3 := by
  have hr (z : Coord n) : (1/2:ℝ)^rad z ≤ (1/2:ℝ)^z.val + (1/2:ℝ)^backIndex z * (1/2) := by
    rw [← pow_succ,show backIndex z + 1 = QXY.side n - z.val by
      have := z.val_lt; unfold backIndex; omega]
    rcases min_choice z.val (QXY.side n - z.val) with h|h <;> rw [rad,h] <;> linarith [show
      0 ≤ (1/2:ℝ)^z.val by positivity,show 0 ≤ (1/2:ℝ)^(QXY.side n-z.val) by positivity]
  have hh := sum_le_sum (s:=univ) fun z _ => hr z
  rw [sum_add_distrib,← sum_mul] at hh
  have he : (∑ y, radial x y) = ∑ z : Coord n, (1/2:ℝ)^rad z :=
    (Equiv.subRight x).sum_comp (fun z => (1/2:ℝ)^rad z)
  rw [he]
  linarith only [hh,geometric (n:=n) (ZMod.val_injective (QXY.side n)),geometric (n:=n) (back_inj (n:=n))]

end Ohmic.Phase.Clock.Dyson.Hot
