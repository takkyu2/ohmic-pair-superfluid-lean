module

public import Ohmic.TiltSize

/-! Reserve a slightly larger hopping coefficient and dominate the tilted hidden edge and its variation. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E X Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [AddCommGroup X]
    [Fintype X] {b n : ℕ} {J u T ρ : ℝ}

def Reserve (J u ρ : ℝ) := 0 < ρ ∧ Real.exp (4*ρ) * J ≤ u

theorem reserve_exists {J u : ℝ} (h : J < u) : ∃ ρ, Reserve J u ρ := by
  have ht : Tendsto (fun x : ℝ => Real.exp (4*x)*J) (𝓝[>] 0) (𝓝 J) := by
    have hc : Continuous (fun x : ℝ => Real.exp (4*x)*J) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi (0:ℝ))).tendsto
  obtain ⟨x,hx,he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds h))).exists
  exact ⟨x,hx,he.le⟩

theorem Reserve.cap (hr : Reserve J u ρ) (hj : 0 ≤ J) (z : Hidden b n) :
    Real.exp (4*ρ*visits z.2.2) * liftRaw b J z ≤ liftRaw b u z := by
  rw [liftRaw,liftRaw,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (uniform_pos _).le
  refine le_trans ?_ (bare_mono b (mul_nonneg (Real.exp_pos _).le hj) hr.2 _)
  rw [mul_comm (4*ρ),Real.exp_nat_mul,bare_eq,bare_eq,← mul_pow,jump,jump,rate,rate]
  simp only [mul_assoc]
  exact le_rfl

def bias (p : E → Ω → ℂ) (u : E → ℂ) (f : Ω → ℤ) (e : E) (z : Ω) :=
  p e z * Complex.exp (u e * f z)

variable {p : E → Hidden b n → ℂ} {f : Hidden b n → ℤ} {a : E → ℂ}

structure Shift (p : E → Hidden b n → ℂ) (f : Hidden b n → ℤ) (J u ρ : ℝ) : Prop where
  base : ∀ e z, ‖p e z‖ = liftRaw b J z
  visits : ∀ z, |f z| ≤ 2 * (Clock.visits z.2.2:ℤ)
  reserve : Reserve J u ρ
  pos : 0 ≤ J

omit [Fintype E] [DecidableEq E] in
theorem Shift.le (h : Shift p f J u ρ) (ha : ∀ i, ‖a i‖ ≤ edgeRadius T ρ)
    (i : E) (z : Hidden b n) :
    ‖bias p a f i z‖ ≤ liftRaw b u z := by
  rw [bias,norm_mul,h.base,mul_comm]
  exact (mul_le_mul_of_nonneg_right (small_rate h.reserve.1 (h.visits z) (ha i))
    (liftRaw_nn h.pos z)).trans (h.reserve.cap h.pos z)

omit [Fintype E] [DecidableEq E] in
theorem Shift.change (h : Shift p f J u ρ) (ha : ∀ i, ‖a i‖ ≤ edgeRadius T ρ)
    (i : E) (z : Hidden b n) :
    ‖bias p a f i z - p i z‖ ≤ liftRaw b u z / (4 * envelope T) := by
  rw [bias,← mul_sub_one,norm_mul,h.base,mul_comm]
  refine (mul_le_mul_of_nonneg_right (small_shift h.reserve.1 (h.visits z) (ha i))
    (liftRaw_nn h.pos z)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.reserve.cap h.pos z) (by unfold envelope; positivity)

end Clock.Dyson

end Phase
end Ohmic
