module

public import Ohmic.Endpoints

/-! An explicit strong-damping window at finite mesh. -/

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
    {D : A → G} {p : A → ℝ} {C B T : ℝ} {n : ℕ}

/-- C is the square root of the reorganizing energy in thermal units,
B the number of blocks and n+1 the number of holding cells per block. -/
def cell (B : ℝ) (n : ℕ) := (B * ((n:ℝ)+1))⁻¹
def rate (C B T : ℝ) (n : ℕ) := T * C * cell B n
def loss (C B : ℝ) (n : ℕ) := C^2 * cell B n / 8
def fine (C B : ℝ) (n : ℕ) := C^2 * cell B n ≤ 1
def endPrice (C T : ℝ) := 16*T/C
def massPrice (B T : ℝ) := Real.exp (17*T^2/B)

theorem cell_pos (hb : 0 < B) (n : ℕ) : 0 < cell B n := by unfold cell; positivity

theorem cells (hb : 0 < B) (n : ℕ) : (n:ℝ)*cell B n ≤ 1/B := by
  unfold cell
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hb]
  nlinarith

theorem eventually_fine (C : ℝ) (hb : 0 < B) : ∀ᶠ n : ℕ in atTop, fine C B n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (C^2/B)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hc := (div_lt_iff₀ hb).mp hk
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn
  rw [fine,cell,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith

structure Regime (C B T : ℝ) (n : ℕ) : Prop where
  c : 0 < C
  b : 0 < B
  t : 0 ≤ T
  large : 32*T ≤ C
  mesh : fine C B n

namespace Regime

theorem ep (h : Regime C B T n) : 0 ≤ endPrice C T := by
  have := h.t
  have := h.c
  unfold endPrice
  positivity

theorem nn (h : Regime C B T n) : 0 ≤ rate C B T n :=
  mul_nonneg (mul_nonneg h.t h.c.le) (cell_pos h.b _).le

theorem loss_rate (h : Regime C B T n) :
    32 * rate C B T n ≤ C^2 * cell B n := by
  unfold rate
  have he := mul_le_mul_of_nonneg_right h.large (mul_pos h.c (cell_pos h.b n)).le
  linarith only [he]

theorem ub (h : Regime C B T n) : rate C B T n ≤ 1 := by
  linarith [h.loss_rate.trans h.mesh]

theorem eps (h : Regime C B T n) : endPrice C T ≤ 1/2 := by
  rw [endPrice,div_le_iff₀ h.c]
  linarith [h.large]

theorem gap (h : Regime C B T n) :
    let u := rate C B T n
    let r := Real.exp (-loss C B n)
    u*r + (1+u^2+u)*r*endPrice C T ≤ endPrice C T := by
  let u := rate C B T n
  have hu : u = endPrice C T * (loss C B n / 2) := by
    have hc := h.c
    unfold u rate endPrice loss
    field_simp
    ring
  have hv : 1+u^2+u ≤ 1 + loss C B n / 2 := by
    have hh : 32*u ≤ C^2 * cell B n := h.loss_rate
    have hm := pow_le_of_le_one h.nn h.ub (show 2 ≠ 0 by decide)
    unfold loss u at *
    linarith only [hh,hm,h.nn]
  have hw := (mul_le_mul_of_nonneg_right hv h.ep)
  have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (loss C B n)) h.ep
  change u*_ + (1+u^2+u)*_*_ ≤ _
  rw [Real.exp_neg,← mul_right_comm (1+u^2+u),← add_mul,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hu,hw,hx]

omit [DecidableEq G] in
theorem rates (h : Regime C B T n) (hp : ∀ a, 0 ≤ p a)
    (hm : ∑ a, p a * bit (D a ≠ 0) ≤ rate C B T n)
    (hz : ∑ a, p a * bit (D a = 0) ≤ 1 + rate C B T n ^ 2) :
    Rates D p (Real.exp (-loss C B n)) (rate C B T n) (rate C B T n ^ 2) (endPrice C T) :=
  ⟨hp,hm,hz,(Real.exp_pos _).le,h.nn,sq_nonneg _,h.ep,h.gap⟩

theorem price (h : Regime C B T n) :
    let u := rate C B T n
    mult u (u^2) (endPrice C T) ^ n ≤ massPrice B T := by
  let u := rate C B T n
  have ht : 0 ≤ cell B n := (cell_pos h.b _).le
  have hu : u^2 ≤ T^2*cell B n := by
    have hh := mul_le_mul_of_nonneg_left h.mesh (mul_nonneg (sq_nonneg T) ht)
    unfold u rate
    linarith only [hh]
  have hv : u * endPrice C T = 16*T^2*cell B n := by
    have := h.c
    unfold u rate endPrice
    field_simp
  have hx : mult u (u^2) (endPrice C T) ≤ Real.exp (17*T^2*cell B n) := by
    unfold mult
    linarith only [hu,hv,Real.add_one_le_exp (17*T^2*cell B n)]
  have hn : 0 ≤ u := h.nn
  have he := h.ep
  refine (pow_le_pow_left₀ (by unfold mult; positivity) hx n).trans ?_
  rw [← Real.exp_nat_mul,massPrice,Real.exp_le_exp]
  rw [div_eq_mul_inv]
  have he' := cells h.b n
  rw [one_div] at he'
  linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg T)]

end Regime

end Clock

end Phase
end Ohmic
