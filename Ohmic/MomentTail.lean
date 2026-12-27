module

public import Ohmic.Laplace

/-! From a Laplace bound and a rare event to a second-moment bound with a square-root gain. -/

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
    {m : Matter} {H : E → Finset V} {A : E → V → ℤ} {s : Bool} {a : E → ℤ}
    {t C P : ℝ}

def chance (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (s : Bool) (a : E → ℤ) :=
  expect H A m (fun z => bit (wind s a z ≠ 0))

def msq (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (s : Bool) (a : E → ℤ) :=
  expect H A m (fun z => (W s a z)^2)

theorem chance_le (H : E → Finset V) (A : E → V → ℤ) (hm : m.Proper) (s : Bool) (a : E → ℤ) :
    chance H A m s a ≤ 1 := by
  rw [← expect_one H A hm]
  exact expect_mono H A hm (observable.mask _) (observable.const 1) fun _ _ => bit_le _

theorem msq_nn (H : E → Finset V) (A : E → V → ℤ) (hm : m.Proper) (s : Bool) (a : E → ℤ) :
    0 ≤ msq H A m s a := expect_nonneg H A hm fun _ => sq_nonneg _

theorem fourth_exp (x : ℝ) :
    (x^2)^2 ≤ 256 * (Real.exp x + Real.exp (-x)) := by
  have h : |x| ≤ 4 * Real.exp (|x|/4) := by linarith [Real.add_one_le_exp (|x|/4)]
  have ht := pow_le_pow_left₀ (abs_nonneg x) h 4
  rw [mul_pow,← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(|x|/4) = |x| by norm_num; ring,
    show (4:ℝ)^4=256 by norm_num,show |x|^4=(x^2)^2 by rw [← sq_abs x]; ring] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem scaled_second (w : ℤ) (t u : ℝ) :
    (2*u*t^2) * (w:ℝ)^2 ≤
      u^2 * 256 * (Real.exp (t*w) + Real.exp (-t*w)) + bit (w ≠ 0) := by
  rw [neg_mul]
  by_cases hw : w = 0
  · simp [hw,bit]
    positivity
  rw [bit_true hw]
  have ht := mul_le_mul_of_nonneg_left (fourth_exp (t*w)) (sq_nonneg u)
  linarith only [ht,sq_nonneg (u * (t*w)^2 - 1)]

theorem msq_le (hm : m.Proper) (hp : 0 < P) (hc : chance H A m s a ≤ P)
    (h₁ : expect H A m (fun z => Real.exp (t * W s a z)) ≤ C)
    (h₂ : expect H A m (fun z => Real.exp (-t * W s a z)) ≤ C) :
    t^2 * msq H A m s a ≤ (256*C + 1/2) * Real.sqrt P := by
  let u := Real.sqrt P
  have hu : 0 < u := Real.sqrt_pos.mpr hp
  have he : u^2 = P := Real.sq_sqrt hp.le
  have hX := exp_wind_test s a t
  have hY := exp_wind_test s a (-t)
  have hZ := observable.mask (fun z => wind s a z ≠ 0)
  have h := expect_mono H A hm (((W_test s a).sq).scale (2*u*t^2))
    (((hX.add hY).scale (u^2 * 256)).add hZ) (fun z _ => scaled_second (wind s a z) t u)
  rw [expect_mul,expect_add _ _ hm ((hX.add hY).scale _) hZ,expect_mul,
    expect_add _ _ hm hX hY] at h
  have ht := h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add h₁ h₂) (by positivity)) hc)
  unfold msq
  apply le_of_mul_le_mul_left _ hu
  rw [← he] at ht
  change u * _ ≤ _ * (_ * u)
  linarith only [ht]

end Clock.Dyson

end Phase
end Ohmic
