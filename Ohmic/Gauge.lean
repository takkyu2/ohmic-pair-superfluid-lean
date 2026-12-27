module

public import Ohmic.Profile2

/-! Evaluation of real gradient work in a source sector. Reduction of the microscopic correlation. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {H : E → Finset V} {b : E → V × V} {m : Matter} {c : Scheme m}
    {u : E → ℝ} {q ρ : ℝ} {z : Current E}

theorem real_dip (x y : V) (g : V → ℝ) :
    ∑ v, (dip x y v:ℝ) * g v = g x - g y := by
  simp [dip,sub_mul,ite_mul,sum_sub_distrib]

omit [DecidableEq E] in
theorem gradient_work (b : E → V × V) (s : Bool) (g : V → ℝ) (z : Current E) :
    work s (gradient b g) z = ∑ v, (net (flowCharge b) (axial s z) v:ℝ) * g v := by
  simp only [net,Int.cast_sum,sum_mul,Int.cast_mul,mul_assoc,flowCharge]
  rw [sum_comm]
  simp only [← mul_sum,real_dip,gradient,work]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem axial_net (A : E → V → ℤ) (s : Bool) (z : Current E) (v : V) :
    net A (axial s z) v = balance A z (v,true) + orient s * balance A z (v,false) := by
  simp only [balance,divergence,net,axial,channel,add_mul,mul_assoc,sum_add_distrib,mul_sum]

omit [DecidableEq E] in
theorem pair_work {x y : V} (h : balance (flowCharge b) z + duo (dip x y) = 0)
    (g : V → ℝ) : work true (gradient b g) z = 2 * (g y - g x) := by
  have he (v : V) : net (flowCharge b) (axial true z) v = -2 * dip x y v := by
    have ht := congrFun h (v,true)
    have hf := congrFun h (v,false)
    simp only [Pi.add_apply,Pi.zero_apply,duo] at ht hf
    rw [axial_net]
    simp [orient]
    omega
  rw [gradient_work]
  simp only [he,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,mul_assoc,← mul_sum,real_dip]
  ring

omit [DecidableEq E] in
theorem closed_work (h : balance (flowCharge b) z = 0) (s : Bool) (g : V → ℝ) :
    work s (gradient b g) z = 0 := by
  simp [gradient_work,axial_net,h]

omit [DecidableEq E] in
theorem work_smul (s : Bool) (r : ℝ) (u : E → ℝ) (z : Current E) :
    work s (fun i => r * u i) z = r * work s u z := by
  simp only [work,mul_sum,mul_assoc]

theorem gauge_price (hc : c.works q) (hw : Wires H (flowCharge b))
    (hr : Reserve m.J c.u ρ) (g : V → ℝ) (r : ℝ)
    (hu : ∀ e, |r * gradient b g e| < edgeRadius c.T ρ) (x y : V) :
    pair H (flowCharge b) m (dip x y) ≤
      Real.exp (cost c.T ρ * squareCost (fun e => r * gradient b g e) - r * (2*(g y-g x))) := by
  let A := flowCharge b
  let v := duo (dip x y)
  let w := r * (2*(g y-g x))
  have ht := exponential_bound hc hw hr true hu v
  have he : thermal H A m (paid A true (fun e => r * gradient b g e) v) =
      Real.exp w * openMass H A m v := by
    rw [thermal,openMass,atCharge,← tsum_mul_left]
    refine tsum_congr fun a => ?_
    change _ = _ * (_ * bit (balance A (j a) + v = 0))
    rw [paid,work_smul]
    by_cases ha : balance A (j a) + v = 0
    · rw [pair_work ha]
      unfold w
      ring
    simp [bit,ha]
  rw [he] at ht
  rw [pair,div_le_iff₀ (Z_pos _ _ hc.proper),Real.exp_sub,div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact ht

end Clock.Dyson

end Phase
end Ohmic
