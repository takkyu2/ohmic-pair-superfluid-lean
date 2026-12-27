module

public import Ohmic.Shield

/-! Microscopic clock words and the pinned visiting penalty on a time interval. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {A G : Type} [AddCommGroup G] [DecidableEq G] {n : ℕ}

abbrev Word (A : Type) (n : ℕ) := Fin n → A

def pre (D : A → G) (x : Word A n) (k : ℕ) : G :=
  ∑ i, if i.val < k then D (x i) else 0

def total (D : A → G) (x : Word A n) := ∑ i, D (x i)

omit [DecidableEq G] in
theorem pre_zero (D : A → G) (x : Word A n) : pre D x 0 = 0 := by simp [pre]

omit [DecidableEq G] in
theorem pre_total (D : A → G) (x : Word A n) : pre D x n = total D x :=
  sum_congr rfl fun i _ => ite_eq_left i.isLt

omit [DecidableEq G] in
theorem pre_cons (D : A → G) (x : Word A n) (a : A) (k : ℕ) :
    pre D (Fin.cons a x : Word A (n+1)) (k+1) = D a + pre D x k := by
  simp [pre,Fin.sum_univ_succ]

omit [DecidableEq G] in
theorem pre_snoc (D : A → G) (x : Word A n) (a : A) {k : ℕ} (hk : k ≤ n) :
    pre D (Fin.snoc x a : Word A (n+1)) k = pre D x k := by
  simp [pre,Fin.sum_univ_castSucc,not_lt.mpr hk]

omit [DecidableEq G] in
theorem total_cons (D : A → G) (x : Word A n) (a : A) :
    total D (Fin.cons a x : Word A (n+1)) = D a + total D x := by
  simp [total,Fin.sum_univ_succ]

omit [DecidableEq G] in
theorem total_snoc (D : A → G) (x : Word A n) (a : A) :
    total D (Fin.snoc x a : Word A (n+1)) = total D x + D a := by
  simp [total,Fin.sum_univ_castSucc]

def stepWeight (r : ℝ) (z : G) := if z = 0 then (1:ℝ) else r

def amplitude (p : A → ℝ) (x : Word A n) := ∏ i, p (x i)

/-- Pin one time cell and penalize all cells visiting a different charge.
For n elementary instants there are n+1 holding cells. -/
def pinned (D : A → G) (p : A → ℝ) (r : ℝ) (x : Word A n) (k : ℕ) :=
  amplitude p x * ∏ i : Fin (n+1), stepWeight r (pre D x i.val - pre D x k)

theorem pinned_cons (D : A → G) (p : A → ℝ) (r : ℝ) (x : Word A n) (a : A) (k : ℕ) :
    pinned D p r (Fin.cons a x : Word A (n+1)) (k+1) =
      pinned D p r x k * (p a * stepWeight r (pre D x k + D a)) := by
  rw [pinned,pinned,amplitude,amplitude,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.val_zero,pre_zero,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,pre_cons,
    add_sub_add_left_eq_sub]
  have h (z : G) : stepWeight r (0 - (D a + z)) = stepWeight r (z + D a) := by
    simp only [zero_sub,stepWeight,neg_eq_zero,add_comm (D a)]
  rw [h]
  ring

theorem pinned_snoc (D : A → G) (p : A → ℝ) (r : ℝ) (x : Word A n) (a : A) :
    pinned D p r (Fin.snoc x a : Word A (n+1)) 0 =
      pinned D p r x 0 * (p a * stepWeight r (total D x + D a)) := by
  rw [pinned,pinned,amplitude,amplitude,Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp only [pre_zero,Fin.snoc_last,Fin.snoc_castSucc,Fin.val_castSucc,Fin.val_last,
    pre_total,total_snoc,sub_zero]
  have h (i : Fin (n+1)) : pre D (Fin.snoc x a : Word A (n+1)) i.val = pre D x i.val :=
    pre_snoc _ _ _ (Nat.lt_succ_iff.mp i.isLt)
  simp only [h]
  ring

theorem pinned_nn {D : A → G} {p : A → ℝ} {r : ℝ} (hp : ∀ a, 0 ≤ p a)
    (hr : 0 ≤ r) (x : Word A n) (k : ℕ) : 0 ≤ pinned D p r x k :=
  mul_nonneg (prod_nonneg fun i _ => hp (x i))
    (prod_nonneg fun _ _ => by unfold stepWeight; split <;> positivity)

end Clock

end Phase
end Ohmic
