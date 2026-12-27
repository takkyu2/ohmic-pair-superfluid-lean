module

public import Ohmic.Scalar

/-! Local integration of tensor products and conversion of a second-moment deficit. -/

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

variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
    {p g f : Ω → ℝ} {s : Finset E} {u v : (E → Ω) → ℝ}

def funds (p : Ω → ℝ) (s : Finset E) (u : (E → Ω) → ℝ) :=
  mean (fun x => dens (density p) s x * u x)

def center (s : Finset E) (g : Ω → ℝ) (x : E → Ω) := ∏ e ∈ s, g (x e)

omit [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem center_uses (s : Finset E) (g : Ω → ℝ) : Uses s (center s g) :=
  fun _ _ h => prod_congr rfl fun e he => congrArg _ (h e he)

omit [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem center_nn (s : Finset E) (hg : ∀ z, 0 ≤ g z) (x : E → Ω) :
    0 ≤ center s g x := prod_nonneg fun _ _ => hg _

omit [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem center_le (s : Finset E) (hg : ∀ z, 0 ≤ g z) (h : ∀ z, g z ≤ f z) (x : E → Ω) :
    center s g x ≤ center s f x := prod_le_prod₀ (fun _ _ => hg _) (fun _ _ => h _)

omit [Nonempty Ω] in
theorem funds_mono (hp : ∀ z, 0 ≤ p z) (h : ∀ x, u x ≤ v x) :
    funds p s u ≤ funds p s v :=
  mean_mono fun x => mul_le_mul_of_nonneg_left (h x)
    (dens_nn (fun _ z => mul_nonneg (by positivity) (hp z)) _ _)

omit [Nonempty Ω] in
theorem funds_add (p : Ω → ℝ) (s : Finset E) (u v : (E → Ω) → ℝ) :
    funds p s (fun x => u x + v x) = funds p s u + funds p s v := by
  simp only [funds,mul_add,avg_add]

omit [Nonempty Ω] in
theorem funds_sub (p : Ω → ℝ) (s : Finset E) (u v : (E → Ω) → ℝ) :
    funds p s (fun x => u x - v x) = funds p s u - funds p s v := by
  simp only [funds,mul_sub,avg_sub]

omit [Nonempty Ω] in
theorem funds_mul (p : Ω → ℝ) (s : Finset E) (a : ℝ) (u : (E → Ω) → ℝ) :
    funds p s (fun x => a * u x) = a * funds p s u := by
  simp only [funds,mul_left_comm _ a,meanL]

omit [Nonempty Ω] in
theorem funds_sum {I : Type} (p : Ω → ℝ) (s : Finset E) (t : Finset I)
    (f : I → (E → Ω) → ℝ) :
    funds p s (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, funds p s (f i) := by
  simp only [funds,mean,mul_sum]
  rw [sum_comm]

theorem funds_product (p : Ω → ℝ) (s : Finset E) (g : E → Ω → ℝ) :
    funds p s (fun x => ∏ i ∈ s, g i (x i)) = ∏ i ∈ s, ∑ z, p z * g i z := by
  let q (i : E) (z : Ω) := density p i z * g i z
  have h (i) : mean (q i) = ∑ z, p z * g i z := by
    have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mean,q,density,mul_assoc,← mul_sum,inv_mul_cancel_left₀ hn]
  simp only [funds,Tensor.dens,← prod_mul_distrib]
  exact (mean_dens s q).trans (prod_congr rfl fun i _ => h i)

theorem funds_sq (p g : Ω → ℝ) (s : Finset E) :
    funds p s (fun x => center s g x ^ 2) = normalizer p g ^ s.card := by
  have h (x : E → Ω) : center s g x ^ 2 = ∏ i ∈ s, g (x i)^2 := by
    rw [center,prod_pow]
  simp only [h]
  rw [funds_product p s (fun _ z => g z^2),prod_const]
  rfl

theorem funds_root (p : Ω → ℝ) (hg : ∀ z, 0 ≤ g z) (s : Finset E) :
    funds p s (fun x => Real.sqrt (center s g x)) = (∑ z, p z * Real.sqrt (g z)) ^ s.card := by
  simp only [center,Real.sqrt_prod _ (fun _ _ => hg _)]
  rw [funds_product p s (fun _ z => Real.sqrt (g z)),prod_const]

theorem interpolate {x y a : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hx : y ≤ x) :
    x-y ≤ a * Real.sqrt x + (a^2)⁻¹ * (x^2-y^2) := by
  have hn := hy.trans hx
  have h₁ := Real.sqrt_nonneg x
  have h₂ := Real.sq_sqrt hn
  by_cases h : Real.sqrt x ≤ a
  · have : x ≤ a * Real.sqrt x := by nlinarith [mul_le_mul_of_nonneg_right h h₁]
    exact le_add_of_le_of_nonneg (by linarith)
      (mul_nonneg (by positivity) (by nlinarith))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  have hh : a^2 ≤ x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx)]

end Clock

end Phase
end Ohmic
