module

public import Ohmic.Diagonal

/-! Uniform diagonal-weight bounds indexed by minimum holes. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

variable {B n : ℕ} [NeZero B] {d : Well} {g : Numbers B n} {m : Minima}

theorem away (d : Well) (g : Numbers B n) (m : Minima) (s a) :
    (d.ν:ℝ) - 1 - d.number g m s a = (holes (g s) (baseHole m s) a:ℝ)-1 := by
  rw [number,Int.cast_sub,Int.cast_natCast]
  ring

theorem diagonal_upper (hd : d.Proper) (ha : d.admitted (d.number g m)) :
    d.diagonal (d.number g m) ≤ double d.γ 0 m := by
  have he (s a) := below_curve (baseHole m s)
    (x:=(holes (g s) (baseHole m s) a:ℝ)) (by exact_mod_cast holes_min _ _ _)
  rw [diagonal,double,upper,upper,← Real.exp_add,Real.exp_le_exp,← neg_add,neg_le_neg_iff]
  refine le_trans (mean_const (B:=Time B n) _).ge (mean_mono fun a => ?_)
  rw [shape,away,away,← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (he true a) (he false a)) hd.warm.le)
    (le_add_of_nonneg_right ?_)
  exact mul_nonneg (mul_nonneg hd.repels.le (by exact_mod_cast (ha true a).1))
    (by exact_mod_cast (ha false a).1)

theorem diagonal_lower {D : ℕ} (hd : d.Proper) (ha : d.admitted (d.number g m))
    (hg : bounded g D) : double d.γ (D+2) m * Real.exp (-(d.U * d.ν^2)) ≤
      d.diagonal (d.number g m) := by
  have he (s a) := above_curve (baseHole m s) D (x:=(holes (g s) (baseHole m s) a:ℝ))
    (by exact_mod_cast holes_min _ _ _) (by exact_mod_cast hg s (baseHole m s) a)
  rw [diagonal,double,upper,upper,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    ← neg_add,← neg_add,neg_le_neg_iff]
  refine le_trans (mean_mono fun a => ?_) (mean_const (B:=Time B n) _).le
  rw [shape,away,away,← mul_add,sq (d.ν:ℝ),← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (he true a) (he false a)) hd.warm.le) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (ha true a).2) hd.repels.le)
    (by exact_mod_cast (ha false a).2) (by exact_mod_cast (ha false a).1)
    (mul_nonneg hd.repels.le (by positivity))

end Well

end Clock

end Phase
end Ohmic
