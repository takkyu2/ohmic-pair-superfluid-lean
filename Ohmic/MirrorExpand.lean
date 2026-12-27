module

public import Ohmic.MirrorTapes

/-! A weighted sum over all occupation records, including canceled paths. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} [Fintype V] {M k n : ℕ} (D E : Data V M)

omit [Fintype V] in
theorem snoc_sums {X : Type} [Fintype X] (f : Word X (k+1) → ℂ) :
    ∑ x, f x = ∑ x : Word X k, ∑ b : X, f (Fin.snoc x b) := by
  rw [← (Fin.snocEquiv (n:=k) (fun _ => X)).sum_comp f,Fintype.sum_prod_type,sum_comm]
  rfl

theorem last_sum (n : ℕ) (p z : Duo V M) (F : Color V M → ℂ) :
    ∑ c, F c * marker D E n c p z =
      ∑ a, ∑ b, F (paint p a b) * (stroke D n a p.1 z.1 * stroke E n b p.2 z.2) := by
  simp only [marker,Matrix.of_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp [mul_ite]

theorem move_last (n : ℕ) (m z : Duo V M) (F : Word (Color V M) (k+1) → ℂ) :
    ∑ w, F w * product (marker D E n) w m z =
      ∑ p : Duo V M, ∑ x : Word (Color V M) k,
        (∑ c, F (Fin.snoc x c) * marker D E n c p z) * product (marker D E n) x m p := by
  rw [snoc_sums,sum_comm (f:=fun p x =>
    (∑ c, F (Fin.snoc x c) * marker D E n c p z) * product (marker D E n) x m p)]
  refine sum_congr rfl fun x _ => ?_
  simp only [product_snoc,Matrix.mul_apply,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
  ring

theorem expand (n : ℕ) (m z : Duo V M) (F : Word (Color V M) k → ℂ) :
    ∑ w, F w * product (marker D E n) w m z =
      ∑ x, ∑ y, F (record m x y) * both D E n m z x y := by
  induction k generalizing z with
  | zero =>
    have h (x y : Tape V 0) : record m x y = default := Subsingleton.elim _ _
    simp [product,Matrix.one_apply,both,paid_zero,h,Prod.ext_iff,ite_and]
    split_ifs <;> first | rfl | exact congrArg F (Subsingleton.elim ..)
  | succ k ih =>
    rw [move_last]
    simp only [ih,last_sum]
    rw [sum_comm]
    conv_rhs => rw [unroll]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    conv_rhs =>
      arg 2
      ext a
      rw [unroll]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [sum_mul,both_append,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => ?_
    by_cases h : both D E n m p x y = 0
    · simp [h]
    rw [record_append D E n m p x y a b h]
    ring

end Ohmic.Mirror
