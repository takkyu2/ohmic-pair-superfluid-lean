module

public import Ohmic.HotBase

/-! Every active vertex pays a factor 1/65536, charged to the adjacent edge clocks. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

def payment (H : E → Finset V) (N : Ω → ℕ) (S : Finset V) (e : E) (u : Ω) :=
  if e ∈ touching H S then cap ^ N u else rest N u

theorem payment_nn (H : E → Finset V) (N : Ω → ℕ) (S : Finset V) (e : E) (u : Ω) :
    0 ≤ payment H N S e u := by
  rw [payment]
  split
  · unfold cap
    positivity
  exact bit_nn _

theorem select_le (h : Modest H N 128 R) (S : Finset V) (x : E → Ω) (v : V) :
    ‖selectSite (ref H (rest N)) (variation H (rest N) R) S v x‖ ≤
      (if v ∈ S then allowance else 1) * ∏ e ∈ Thin.incident H v, payment H N S e (x e) := by
  have h₀ := prod_nonneg (s:=Thin.incident H v) (fun e _ => payment_nn H N S e (x e))
  by_cases hv : v ∈ S
  · rw [selectSite,ite_eq_left hv,ite_eq_left hv,variation,Pi.sub_apply,Pi.sub_apply,liftSite]
    by_cases hc : clear H N v x
    · rw [h.unit v x hc,Complex.ofReal_one, ref_clear hc,sub_self,norm_zero]
      exact mul_nonneg (by norm_num [allowance]) h₀
    rw [ref_busy hc,sub_zero,Complex.norm_real,Real.norm_of_nonneg (h.nn v x)]
    refine (h.bound v x).trans ((charge (Nat.pos_of_ne_zero (mt count_zero.mp hc))).trans_eq ?_)
    rw [count,← prod_pow_eq_pow_sum]
    exact congrArg (_ * ·) (prod_congr rfl fun e he =>
      (ite_eq_left (show e ∈ touching H S from mem_biUnion.mpr ⟨v,hv,he⟩)).symm)
  rw [selectSite,ite_eq_right hv,ite_eq_right hv,one_mul]
  by_cases hc : clear H N v x
  · rw [ref_clear hc,norm_one]
    refine le_of_eq (Eq.symm (prod_eq_one fun e he => ?_))
    simp [payment,rest,hc e he,bit_true]
  rw [ref_busy hc,norm_zero]
  exact h₀

variable [Fintype V]

theorem all_le (hc : ∀ e, (H e).card = 2) (h : Modest H N 128 R)
    (S : Finset V) (x : E → Ω) :
    ‖∏ i, selectSite (ref H (rest N)) (variation H (rest N) R) S i x‖ ≤
      allowance ^ S.card * ∏ e, payment H N S e (x e)^2 := by
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => select_le h S x i)).trans_eq ?_
  rw [prod_mul_distrib,distribute_all hc (fun e => payment H N S e (x e))]
  simp

end Ohmic.Phase.Clock.Dyson.Hot
