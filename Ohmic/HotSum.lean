module

public import Ohmic.HotActivity

/-! The tilted edge mass costs only on edges meeting the activity. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

variable [Fintype Ω]

def realLift (E : Type) (p : Ω → ℝ) (_ : E) (u : Ω) : ℂ := p u

theorem Small.charged (h : Small H N p) (S : Finset V) :
    (∑ x : E → Ω, (∏ e, p (x e)) * ∏ e, payment H N S e (x e)^2) ≤
      2^(S.card * 6) := by
  have hu (e) : 0 ≤ ∑ u, p u * payment H N S e u^2 :=
    sum_nonneg fun _ _ => mul_nonneg (h.nn _) (sq_nonneg _)
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : E => Ω) (fun e u => p u * payment H N S e u ^ 2)]
  refine (prod_le_prod₀ (g:=fun e => if e ∈ touching H S then 2 else 1)
    (fun e _ => hu e) (fun e _ => ?_)).trans ?_
  · by_cases he : e ∈ touching H S
    · simpa only [payment,ite_eq_left he] using h.tilt
    simpa only [payment,ite_eq_right he] using h.unit.le
  simpa using pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) (show (touching H S).card ≤ S.card * 6 from spread h.degree S)

variable [Fintype V]

theorem Small.sparse (h : Small H N p) (hr : Modest H N 128 R) :
    LocalSum.Sparse (near H) (activity H (rest N) (realLift E p) R) := by
  refine ref_sparse h.ends h.degree (fun _ => ?_) hr.uses fun S => ?_
  · simpa [realLift] using congrArg Complex.ofReal h.unit
  rw [activity, Tensor.block, Tensor.moment, Tensor.eval]
  have hpay : allowance ^ S.card * 2 ^ (S.card * 6) = LocalSum.budget ^ S.card := by
    rw [Nat.mul_comm,pow_mul,← mul_pow]
    norm_num [allowance,LocalSum.budget]
  refine (norm_sum_le ..).trans (le_trans ?_ ((mul_le_mul_of_nonneg_left (h.charged S)
    (pow_nonneg (by norm_num [allowance]) _)).trans_eq hpay))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,Tensor.weight,norm_prod,mul_left_comm (allowance ^ S.card) _]
  simpa only [realLift,Complex.norm_real,Real.norm_of_nonneg (h.nn _)] using
    mul_le_mul_of_nonneg_left (all_le h.ends hr S x)
      (prod_nonneg (s:=univ) (fun e _ => h.nn (x e)))

end Ohmic.Phase.Clock.Dyson.Hot
