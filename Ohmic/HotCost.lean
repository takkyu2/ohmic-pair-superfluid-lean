module

public import Ohmic.HotIdle

/-! Compare a static allowed occupation with the minimum-hole majorant. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} [NeZero B] {d : Well}

open Well

theorem holes_off (k : ℕ) (a : Time B n) : holes (fun _ => 0) k a = (k:ℤ) := by
  have he : peak (B:=B) (n:=n) (fun _ => 0) = 0 := by
    obtain ⟨_,he⟩ := reaches (B:=B) (n:=n) (fun _ => 0)
    exact he.symm
  simp [holes,he]

theorem static (d : Well) (m : Minima) (s : Bool) (a : Time B n) :
    d.number 0 m s a = (d.ν:ℤ) - baseHole m s := by
  change _ - holes (fun _ => 0) _ _ = _
  rw [holes_off]

theorem fits {m : Minima} (hm : m ∈ Well.space (d.ν+1)) :
    d.admitted (B:=B) (n:=n) (d.number 0 m) := by
  intro s a
  rw [static]
  have := Well.base_bound hm s
  omega

theorem side_cost (k : ℕ) : ((k:ℝ)-1)^2 ≤ ((k-1:ℕ):ℝ)^2 + 1 := by
  cases k <;> simp

theorem under (h : d.Proper) {m : Minima} (hm : m ∈ Well.space (d.ν+1)) :
    double d.γ 0 m ≤ Real.exp (3*d.γ) * d.diagonal (B:=B) (n:=n) (d.number 0 m) := by
  have ha := fits (B:=B) (n:=n) hm
  have he (a : Time B n) (s : Bool) :
      ((d.ν:ℝ)-1-d.number 0 m s a)^2 ≤ ((baseHole m s - 1:ℕ):ℝ)^2+1 := by
    rw [away]
    change ((holes (fun _ => 0) _ a:ℝ)-1)^2 ≤ _
    rw [holes_off,Int.cast_natCast]
    exact side_cost _
  rw [double,upper,upper,← Real.exp_add,diagonal,← Real.exp_add,Real.exp_le_exp]
  simp only [add_zero]
  rw [← sub_eq_add_neg (3*d.γ),le_sub_comm]
  refine le_trans (mean_mono fun a => ?_) (mean_const (B:=Time B n) _).le
  have hs := mul_le_mul_of_nonneg_left (add_le_add (he a true) (he a false)) h.warm.le
  simp only [baseHole,ite_true,Bool.false_eq_true,ite_false] at hs
  have hu : d.U * (d.number 0 m true a:ℝ) * (d.number 0 m false a:ℝ) ≤ d.U*d.ν^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (ha true a).2) h.repels.le)
      (by exact_mod_cast (ha false a).2) (by exact_mod_cast (ha false a).1)
      (mul_nonneg h.repels.le (by positivity))
  unfold shape
  linarith only [hs,hu,h.small]

end Ohmic.Phase.Clock.Dyson.Hot
