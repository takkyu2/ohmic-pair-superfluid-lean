module

public import Ohmic.Region

/-! A uniform estimate for the rejected part of any seven-site window. -/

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

variable {V E Ω : Type} [Fintype V] [Fintype E] {B n b : ℕ} {C T w J : ℝ}

def count (x : Record E B n) := ∑ i, number (x i)

def reject (d : E → Mark → V → ℤ) (K : ℕ) (x : Record E B n) :=
  defect d x ∨ K ≤ count x

def spill (T : ℝ) (b K : ℕ) := 4 * Real.exp (17*T^2) * envelope T / b + envelope T / 2^K

theorem damped_nn (d : E → Mark → V → ℤ) (w : ℝ) (hc : 0 ≤ C) (hj : 0 ≤ J)
    (t : Time B n → ℝ) (x : Record E B n) : 0 ≤ damped d w C J t x := by
  unfold damped clockMass
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (Real.exp_pos _).le
  rw [weight_trace]
  unfold rate cell
  positivity

theorem damped_tilt (d : E → Mark → V → ℤ) (w C J a : ℝ) (t : Time B n → ℝ)
    (x : Record E B n) : damped d w C (a*J) t x = a^count x * damped d w C J t x := by
  have h : rate C B (a*J) n = a * rate C B J n := by simp [rate,mul_assoc]
  simp only [damped,clockMass,weight_trace,h,mul_pow,prod_mul_distrib,count,
    Finset.prod_pow_eq_pow_sum,mul_assoc]

/-- Only a bounded number of edges is involved in the estimate below. -/
structure Warm (b n : ℕ) (J T w : ℝ) (t : Time (bins b) n → ℝ) : Prop where
  scale : Range b n T
  j : 0 < J
  room : 12 * 42 * (2*J) ≤ T
  low : 0 < w
  high : w < 1
  time : ∀ i, t i ∈ Set.Icc (0:ℝ) 1

variable {t : Time (bins b) n → ℝ}

theorem Warm.upper (h : Warm b n J T w t) (he : Fintype.card E ≤ 42) :
    12 * (Fintype.card E:ℝ) * (2*J) ≤ T :=
  le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast he : (Fintype.card E:ℝ) ≤ 42) (by norm_num)) (by linarith [h.j])) h.room

theorem Warm.base (h : Warm b n J T w t) (he : Fintype.card E ≤ 42) :
    12 * (Fintype.card E:ℝ) * J ≤ T := by linarith [h.upper he,h.scale.t]

theorem thermal_reject (h : Warm b n J T w t) (he : Fintype.card E ≤ 42)
    {d : E → Mark → V → ℤ} (hd : ∀ e m, d e m ≠ 0) (K : ℕ) :
    ∑ x, damped d w (strength b) J t x * bit (reject d K x) ≤ spill T b K := by
  have hv := add_le_add (thermal_defect h.scale h.j (h.base he) hd h.low h.high h.time)
    (div_le_div_of_nonneg_right (thermal_mass h.scale (by linarith [h.j] : 0 < 2*J)
      (h.upper he) hd h.low h.high h.time) (by positivity : (0:ℝ) ≤ 2^K))
  rw [sum_div,← sum_add_distrib] at hv
  refine le_trans (sum_le_sum fun x _ => ?_) hv
  have hp := damped_nn d w h.scale.cp.le h.j.le t x
  rw [damped_tilt]
  by_cases h₁ : defect d x
  · rw [bit_true h₁,bit_true (show reject d K x from Or.inl h₁),mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [bit_false h₁,mul_zero,zero_add]
  by_cases h₂ : K ≤ count x
  · rw [bit_true (show reject d K x from Or.inr h₂),mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h₂) hp
  rw [bit_false (show ¬reject d K x from not_or.mpr ⟨h₁,h₂⟩),mul_zero]
  positivity

variable [DecidableEq V] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
    {H : E → Finset V} {A : E → V → ℤ}
    {p : Ω → ℝ} {π : Ω → Stream (bins b) n} {ρ : E → Ω → ℝ}

def rare (H : E → Finset V) (A : E → V → ℤ) (π : Ω → Stream B n)
    (K : ℕ) (u : Finset V) (x : E → Ω) :=
  reject (inc (inner H A u)) K (pack (π ∘ Tensor.restrict (touching H u) x))

omit [Fintype V] [Fintype E] [DecidableEq E] [Nonempty Ω] in
theorem density_mono (s : Finset E) (x : E → Ω) (hρ : ∀ i y, 0 ≤ ρ i y)
    (hu : ∀ i y, ρ i y ≤ density p i y) : dens ρ s x ≤ dens (density p) s x :=
  prod_le_prod₀ (fun i _ => hρ i _) (fun i _ => hu i _)

omit [Fintype V] in
theorem region_mass (h : Warm b n J T w t) (ha : Linked H A)
    (hz : ∀ v, (Thin.incident H v).card ≤ 6) (u : Finset V) (hu : u.card ≤ 7)
    (hp : ∀ y, ∑ z, p z * bit (π z = y) = weight (strength b) J y)
    (hρ : ∀ i y, 0 ≤ ρ i y) (hd : ∀ i y, ρ i y ≤ density p i y) :
    mean (fun x => dens ρ (touching H u) x *
      ∏ v ∈ u, bath A w (strength b) t v (π ∘ x)) ≤ envelope T := by
  have hh := push_thermal ha u w t hp (fun _ => 1)
  simp only [mul_one] at hh
  refine le_trans (mean_mono fun x => mul_le_mul_of_nonneg_right (density_mono _ _ hρ hd)
    (prod_nonneg fun i _ => (bath_pos ..).le)) ?_
  rw [hh]
  have hr := thermal_mass (E:=↥(touching H u)) (V:=↥u) (d:=inc (inner H A u))
    h.scale h.j (h.base (touch_card hz hu)) (inner_ne ha u) h.low h.high h.time
  refine le_trans (le_of_eq ?_) hr
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

omit [Fintype V] in
theorem region_rare (h : Warm b n J T w t) (ha : Linked H A)
    (hz : ∀ v, (Thin.incident H v).card ≤ 6) (u : Finset V) (hu : u.card ≤ 7)
    (hp : ∀ y, ∑ z, p z * bit (π z = y) = weight (strength b) J y)
    (hρ : ∀ i y, 0 ≤ ρ i y) (hd : ∀ i y, ρ i y ≤ density p i y) (K : ℕ) :
    mean (fun x => dens ρ (touching H u) x *
      (∏ v ∈ u, bath A w (strength b) t v (π ∘ x)) * bit (rare H A π K u x)) ≤ spill T b K := by
  have hh := push_thermal ha u w t hp (fun y => bit (reject (inc (inner H A u)) K y))
  refine le_trans (mean_mono fun x => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (density_mono _ _ hρ hd)
      (prod_nonneg fun i _ => (bath_pos ..).le)) (bit_nn _)) ?_
  unfold rare
  rw [hh]
  have hr := thermal_reject (E:=↥(touching H u)) (V:=↥u) (d:=inc (inner H A u))
    h (touch_card hz hu) (inner_ne ha u) K
  refine le_trans (le_of_eq ?_) hr
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end Clock

end Phase
end Ohmic
