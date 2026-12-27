module

public import Ohmic.Visit

/-! Joint estimates for open paths, uniform in the position of the pinned time. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {A G : Type} [Fintype A] [AddCommGroup G] [DecidableEq G]
    {D : A → G} {p : A → ℝ} {r u v l : ℝ} {n : ℕ}

def pane (D : A → G) (p : A → ℝ) (r : ℝ) (k : ℕ) (a b : Bool) (x : Word A n) :=
  pinned D p r x k * flag a (pre D x k) * flag b (total D x - pre D x k)

namespace Rates

omit [DecidableEq G] in
theorem mul_nn (h : Rates D p r u v l) : 0 ≤ mult u v l :=
  add_nonneg (add_nonneg zero_le_one h.vp) (mul_nonneg h.up h.lp)

theorem panes (h : Rates D p r u v l) {k : ℕ} (hk : k ≤ n) (a b : Bool) :
    ∑ x : Word A n, pane D p r k a b x ≤ mult u v l ^ n * tax l a * tax l b := by
  induction n generalizing k a b with
  | zero =>
    have hk' : k = 0 := by omega
    subst k
    cases a <;> cases b <;>
      simp [pane,pinned,amplitude,flag,bit,total,tax,pre_zero,stepWeight,h.lp,mul_nonneg h.lp h.lp]
  | succ n ih =>
    cases k with
    | zero =>
      let w (x : Word A n) := pinned D p r x 0 * flag a (pre D x 0)
      have hs (b : Bool) : ∑ x, w x * flag b (total D x) ≤ mult u v l ^ n * tax l a * tax l b := by
        simpa only [pane,w,pre_zero,sub_zero] using ih (k:=0) (Nat.zero_le n) a b
      have hm := h.extend b (mul_nonneg (pow_nonneg h.mul_nn n) (tax_nn h.lp a))
        (fun x => mul_nonneg (pinned_nn h.pos h.nonneg x _) (flag_nn _ _)) hs
      rw [← (Fin.snocEquiv (n:=n) (fun _ => A)).sum_comp,
        Fintype.sum_prod_type_right,pow_succ]
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_))
        (hm.trans_eq (by ring))
      change pane D p r 0 a b (Fin.snoc x i : Word A (n+1)) = _
      simp only [pane,pinned_snoc,total_snoc,pre_zero,sub_zero]
      ring
    | succ k =>
      let w (x : Word A n) := pinned D p r x k * flag b (total D x - pre D x k)
      have hs (a : Bool) : ∑ x, w x * flag a (pre D x k) ≤ mult u v l ^ n * tax l b * tax l a := by
        simpa only [pane,w,mul_right_comm] using ih (Nat.le_of_succ_le_succ hk) a b
      have hm := h.extend a (mul_nonneg (pow_nonneg h.mul_nn n) (tax_nn h.lp b))
        (fun x => mul_nonneg (pinned_nn h.pos h.nonneg x _) (flag_nn _ _)) hs
      rw [← (Fin.consEquiv (n:=n) (fun _ => A)).sum_comp,
        Fintype.sum_prod_type_right,pow_succ]
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_))
        (hm.trans_eq (by ring))
      change pane D p r (k+1) a b (Fin.cons i x : Word A (n+1)) = _
      simp only [pane,pinned_cons,total_cons,pre_cons,add_sub_add_left_eq_sub]
      rw [add_comm (D i) (pre D x k)]
      ring

theorem all (h : Rates D p r u v l) {k : ℕ} (hk : k ≤ n) :
    ∑ x : Word A n, pinned D p r x k ≤ mult u v l ^ n * (1+l)^2 := by
  have h₁ := add_le_add (h.panes hk false false) (h.panes hk false true)
  have h₂ := add_le_add (h.panes hk true false) (h.panes hk true true)
  have he (x : Word A n) :
      pane D p r k false false x + pane D p r k false true x +
      (pane D p r k true false x + pane D p r k true true x) = pinned D p r x k := by
    simp only [pane,← mul_add,flag_split,mul_one]
  have hh := add_le_add h₁ h₂
  simp only [← sum_add_distrib,he,tax,Bool.false_eq_true,↓reduceIte] at hh
  exact hh.trans_eq (by ring)

theorem unmatched (h : Rates D p r u v l) {k : ℕ} (hk : k ≤ n) :
    ∑ x : Word A n, pinned D p r x k * bit (total D x ≠ 0) ≤
      mult u v l ^ n * (2*l+l^2) := by
  have hh := add_le_add (h.panes hk false true)
    (add_le_add (h.panes hk true false) (h.panes hk true true))
  simp only [← sum_add_distrib,tax,Bool.false_eq_true,↓reduceIte] at hh
  refine le_trans (sum_le_sum fun x _ => ?_) (hh.trans_eq (by ring))
  have hn := pinned_nn (D:=D) h.pos h.nonneg x k
  by_cases hs : pre D x k = 0
  · simp [pane,flag,bit,hs]
  have he : flag false (total D x - pre D x k) + flag true (total D x - pre D x k) = 1 :=
    flag_split _
  simp only [pane,← mul_add,he,mul_one,show flag false (pre D x k) = 0 from bit_false hs,
    show flag true (pre D x k) = 1 from bit_true hs,mul_zero,zero_mul,zero_add]
  exact mul_le_of_le_one_right hn (bit_le _)

end Rates

end Clock

end Phase
end Ohmic
