module

public import Ohmic.SeamWork

/-! A uniform exponential bound for a rescaled winding variable, for both signs. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [DecidableEq I] {n : ℕ} {b : E → V × V} {dir : E → I} {π : I → V → Coord n}
    {m : Matter} {c : Scheme m} {ρ q : ℝ} {H : E → Finset V} {A : E → V → ℤ}

theorem exp_wind_test (s : Bool) (a : E → ℤ) (t : ℝ) :
    observable (fun z => Real.exp (t * W s a z)) := by
  simpa only [work_smul,W_eq] using work_test s (fun e => t * (a e:ℝ))

theorem exp_estimate (hc : c.works q) (hw : Wires H A)
    (hr : Reserve m.J c.u ρ) (s : Bool) {u : E → ℝ} (hu : ∀ e, |u e| < edgeRadius c.T ρ) :
    expect H A m (fun z => Real.exp (work s u z)) ≤ Real.exp (cost c.T ρ * squareCost u) := by
  have he : closed A (fun z => Real.exp (work s u z)) = paid A s u 0 := by
    funext z
    rw [closed,paid,add_zero,mul_comm]
  rw [expect,he,div_le_iff₀ (Z_pos H A hc.proper)]
  exact exponential_bound hc hw hr s hu _

omit [DecidableEq E] [DecidableEq V] in
theorem Axes.strip_cost (h : Axes n b dir π) (i : I) (v : ℝ) :
    squareCost (fun e => v * strip dir i e) ≤ (Fintype.card V : ℝ) * v^2 := by
  let S := univ.filter (fun e => dir e = i)
  have hinj : Set.InjOn (fun e => (b e).1) (S : Set E) := by
    intro x hx y hy hxy
    exact h.left (Prod.ext hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have hS : S.card ≤ Fintype.card V :=
    (card_le_card_of_injOn _ (fun e _ => mem_univ _) hinj).trans_eq (card_univ)
  have he (e) : (v * strip dir i e)^2 = if dir e = i then v^2 else 0 := by
    by_cases hi : dir e = i <;> simp [strip,bit,hi]
  simp only [squareCost,he,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (sq_nonneg _)

theorem strip_bound (hc : c.works q) (hw : Wires H (flowCharge b))
    (hr : Reserve m.J c.u ρ) (h : Axes n b dir π) (s : Bool) (i : I)
    {v : ℝ} (hv : |v| < edgeRadius c.T ρ) :
    expect H (flowCharge b) m (fun z => Real.exp
      ((v * QXY.side n) * W s (seamAt b dir π i) z)) ≤
      Real.exp (cost c.T ρ * ((Fintype.card V:ℝ) * v^2)) := by
  have hu (e : E) : |v * strip dir i e| < edgeRadius c.T ρ := by
    rw [abs_mul,strip,abs_of_nonneg (bit_nn _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bit_le _)).trans_lt hv
  refine le_trans (le_of_eq (expect_congr H (flowCharge b) m
    (g:=fun z => Real.exp (work s (fun e => v * strip dir i e) z)) ?_)) ?_
  · intro z hz
    rw [work_smul,h.spread _ _ hz,mul_assoc]
  exact (exp_estimate hc hw hr s hu).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (h.strip_cost i v) (cost_pos c.T hr.1).le))

end Clock.Dyson

end Phase
end Ohmic
