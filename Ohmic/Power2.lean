module

public import Ohmic.Gauge

/-! An algebraic upper bound for the pair two-point function at every separation on every square torus. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open QXY.Dipole

variable {n : ℕ} {m : Matter} {c : Scheme m} {q ρ r : ℝ}

structure Budget (c : Scheme m) (ρ r : ℝ) : Prop where
  allow : Reserve m.J c.u ρ
  positive : 0 < r
  small : r < edgeRadius c.T ρ
  cost_le : 32 * cost c.T ρ * r ≤ 1

theorem cost_pos (T : ℝ) {ρ : ℝ} (h : 0 < ρ) : 0 < cost T ρ :=
  slope_pos (radius_positive T h) _

theorem make_budget (hc : c.works q) : ∃ ρ r, Budget c ρ r := by
  obtain ⟨ρ,hρ⟩ := reserve_exists hc.fixed.room
  have hR := radius_positive c.T hρ.1
  have hC := cost_pos c.T hρ.1
  refine ⟨ρ,min (edgeRadius c.T ρ / 2) (1/(32*cost c.T ρ)),hρ,by positivity,
    (min_le_left ..).trans_lt (by linarith),?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact min_le_right ..

theorem Budget.energy (hb : Budget c ρ r) (x : Site n) (d : ℕ) :
    cost c.T ρ * squareCost (fun e => r * planeField x d e) ≤ r * series d := by
  have hr := hb.positive
  have hh := cost_pos c.T hb.allow.1
  have hs := series_nn' d
  have he : squareCost (fun e => r * planeField x d e) = r^2 * squareCost (planeField x d) := by
    simp only [squareCost,mul_pow,mul_sum]
  rw [he]
  calc
    _ ≤ cost c.T ρ * (r^2 * (32 * series d)) := by gcongr; exact plane_cost x d
    _ = (32 * cost c.T ρ * r) * (r * series d) := by ring
    _ ≤ r * series d := mul_le_of_le_one_left (by positivity) hb.cost_le

def upperCurve (r : ℝ) (d : ℕ) := (1+(d:ℝ))^(-r)

theorem pair_power (hc : c.works q) (hb : Budget c ρ r) (x y : Site n) :
    pair2 m x y ≤ upperCurve r (R (y-x)) := by
  let d := R (y-x)
  have hr := hb.positive
  have hu (e : Bond n) : |r * planeField x d e| < edgeRadius c.T ρ := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (plane_slope x d e).1).trans_lt hb.small
  refine (gauge_price hc (plane_wires n) hb.allow (profile x d) r hu x y).trans ?_
  have hx : profile x d x = 0 := by simp [profile,cutoff,R_zero,series]
  have hy : profile x d y = series d := by simp [profile,cutoff,d]
  rw [hx,hy,upperCurve,Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  change cost c.T ρ * squareCost (fun e => r * planeField x d e) - r * (2*(series d-0)) ≤
    Real.log (1+(d:ℝ)) * -r
  linarith only [hb.energy x d,mul_le_mul_of_nonneg_left (log_le_series d) hr.le]

end Clock.Dyson

end Phase
end Ohmic
