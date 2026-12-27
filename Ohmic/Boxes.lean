module

public import Ohmic.Cube
public import Ohmic.PatchMean

/-! Translation of a box in each coordinate direction. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Cube

variable {n m k : ℕ} {X : Type} [AddCommGroup X] [Fintype X]
    (s : Scale) (χ : Ch X) (a : ℂ)

def scatter (y : Site n) (z : Fin m × Fin m) : Site n :=
  (y.1 + (z.1.val : Coord n), y.2 + (z.2.val : Coord n))

theorem embed (hm : m ≤ side n) (y : Site n) :
    Function.Injective (scatter (m:=m) y) := by
  have hi : Function.Injective (fun z : Fin m => (z.val : Coord n)) := by
    intro i j h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at he
    exact Fin.ext he
  intro i j h
  exact Prod.ext (hi (add_left_cancel (congrArg Prod.fst h)))
    (hi (add_left_cancel (congrArg Prod.snd h)))

def spot (p : Vertex n) (i : Triple (Fin m)) : Vertex n :=
  (p.1 + (i.1.val : Coord n), scatter p.2 i.2)

def box (m : ℕ) (p : Vertex n) (θ : Vertex n → X) :=
  mean (fun i : Triple (Fin m) => Slice.spin χ a (θ (spot p i)))

omit [Fintype X] in
theorem rotated (m : ℕ) (p : Vertex n) (θ : Vertex n → X) (b : Bool) :
    box χ a m p θ = box χ a m (turn b p) (θ ∘ turn b) := by
  unfold box mean
  congr 1
  refine Fintype.sum_equiv (turn b) _ _ fun j => ?_
  cases b <;> rfl

def shift (k : ℕ) (p : Vertex n) : Vertex n := (p.1+(k : Coord n),p.2)

theorem bound (ha : ‖a‖=1) (hp : 0 < m) (hm : m ≤ side n) (p : Vertex n) (hk : k ≤ side n) :
    Control (density s χ) (↑k * slack / (m:ℝ)^2)
      (box χ a m (shift k p)) (box χ a m p) := by
  let _ : NeZero m := ⟨hp.ne'⟩
  let v := fun (q : Vertex n) (i : Fin m) (θ : Vertex n → X) =>
    mean fun j : Fin m × Fin m => Slice.spin χ a (θ (spot q (i,j)))
  have he (q : Vertex n) : box χ a m q = fun θ => mean (fun i => v q i θ) := by
    funext θ
    simp only [box,mean,v,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,
      ← mul_sum]
    ring
  rw [he,he]
  refine Control.average (fun θ => (positive s χ θ).le) fun i => ?_
  have hh := Slice.patch s χ (half s χ) (half_nn s χ) a ha (embed hm p.2)
    (p.1+(i.val : Coord n)) k hk
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq,← div_eq_mul_inv] at hh
  refine Control.equiv (Equiv.curry _ _ _) hh (to_chain s χ) (fun θ => ?_) (fun θ => rfl)
  simp only [v,spot,shift,Equiv.curry_apply,Function.curry_apply,add_right_comm p.1]

theorem crosswise (ha : ‖a‖=1) (hp : 0 < m) (hm : m ≤ side n)
    (p : Vertex n) (hk : k ≤ side n) (b : Bool) :
    Control (density s χ) (↑k * slack / (m:ℝ)^2)
      (box χ a m (turn b (shift k (turn b p)))) (box χ a m p) := by
  refine Control.equiv ((turn b).symm.arrowCongr (Equiv.refl X))
    (bound s χ a ha hp hm (turn b p) hk) (fun θ => rotate s χ θ b) (fun θ => ?_)
      (fun θ => rotated χ a m p θ b)
  rw [rotated χ a m _ θ b]
  cases b <;> rfl

end Cube

end Phase
end Ohmic
