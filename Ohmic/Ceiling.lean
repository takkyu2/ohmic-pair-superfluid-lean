module

public import Ohmic.Offer
public import Ohmic.Bridge

/-! Upper comparison on a single edge, including arbitrarily large exceptional currents. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {Ω : Type} [Fintype Ω] {b n N : ℕ} {J a w T : ℝ} {τ : Time (bins b) n → ℝ}
    {d : Device Ω b n}

theorem upper_split (b n : ℕ) (J a : ℝ) (x : Tape b n) :
    pulses (jump b n J) (cooling b n a) x =
      if paired x then bare b J x * absorb (a * strong b^2) x ^ 2 else 0 := by
  simpa [mass,pay] using pulses_mass_eq b J a 1 x

theorem upper_cap (h : Warm b n (4*J) T w τ) (hw : w ≤ 1/2)
    (hp : ∀ z, 0 ≤ d.p z) (hg : ∀ z, 0 ≤ d.g z)
    (hraw : ∀ y, ∑ z, d.p z * bit (d.read z = y) = bare b J y)
    (hv : ∀ z, d.g z ≤ modest b (d.read z))
    (hl : ∀ z, 0 < d.g z → ¬paired (d.read z) → N ≤ visits (d.read z))
    (ht : 0 < d.θ) :
    normalizer d.p d.cap ≤ Real.exp (4*J^2/d.θ) + envelope T / 2^N := by
  let f (y : Tape b n) :=
    if paired y then absorb (d.θ * strong b^2) y ^ 2 else 0
  let g (y : Tape b n) := modest b y * bit (N ≤ visits y)
  have hu : ∑ z, d.p z * f (d.read z) ≤ Real.exp (4*J^2/d.θ) := by
    rw [sum_push hraw]
    refine le_trans (le_of_eq ?_) (mass_upper h.scale.pos ht n J)
    exact sum_congr rfl fun y _ => by rw [upper_split]; simp [f,mul_ite]
  have hh : ∑ z, d.p z * g (d.read z) ≤ envelope T / 2^N := by
    rw [sum_push hraw]
    exact tail_bound h hw N
  refine le_trans ?_ (add_le_add hu hh)
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp _)
  have h₀ : 0 ≤ g (d.read z) := mul_nonneg (absorb_pos ..).le (bit_nn _)
  by_cases hy : paired (d.read z)
  · rw [Device.cap,ite_eq_left hy]
    simp only [f,ite_eq_left hy]
    exact le_add_of_nonneg_right h₀
  have h₁ : f (d.read z) = 0 := ite_eq_right hy
  rw [h₁,zero_add,Device.cap,ite_eq_right hy]
  rcases (hg z).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide)]
    exact h₀
  have h₂ : modest b (d.read z) ≤ 1 := absorb_le (by positivity) _
  unfold g
  rw [bit_true (hl z he hy),mul_one,sq]
  exact (mul_le_of_le_one_right he.le ((hv z).trans h₂)).trans (hv z)

theorem error_limit (t : ℝ) :
    Tendsto (fun b => bernoulliError (bins b) t) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2).const_mul
    (Real.exp (4*t) * (4*t)^2)
  simpa only [bernoulliError,cast_bins,div_eq_mul_inv,mul_assoc,inv_pow,
    Pi.inv_apply,zero_pow (by decide : 2 ≠ 0),mul_zero] using h

theorem tail_limit (T : ℝ) : Tendsto (fun N : ℕ => envelope T / 2^N) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul (envelope T)

end Clock

end Phase
end Ohmic
