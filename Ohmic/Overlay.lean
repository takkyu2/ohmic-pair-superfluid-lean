module

public import Ohmic.Substrate

/-! An activity costs only the phases on the touched edges. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

open Clock

variable {E V Ω : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {p : E → Ω → ℂ} {g u : Ω → ℝ} {c ε : ℝ}

def overlay (p : E → Ω → ℂ) (u g : Ω → ℝ) (s : Finset E) (e : E) (z : Ω) : ℂ :=
  if e ∈ s then p e z else ↑(u z / normalizer u g)

def realLaw (u g : Ω → ℝ) (s : Finset E) (e : E) (z : Ω) : ℝ :=
  u z / if e ∈ s then 1 else normalizer u g

omit [Fintype E] [Nonempty Ω] in
theorem overlay_normal (hp : NormalAt p g) (hg : 1 ≤ normalizer u g) (s : Finset E) :
    NormalAt (overlay p u g s) g := by
  intro e
  by_cases he : e ∈ s
  · simpa [overlay,he] using hp e
  have hh : (normalizer u g : ℂ) ≠ 0 := by exact_mod_cast (show normalizer u g ≠ 0 by linarith)
  simp only [overlay,ite_eq_right he,Complex.ofReal_div,div_mul_eq_mul_div,← sum_div]
  rw [div_eq_one_iff_eq hh,normalizer]
  simp

omit [Nonempty Ω] in
theorem overlay_bound (hp : ∀ e z, ‖p e z‖ ≤ c * u z)
    (hu : ∀ z, 0 ≤ u z) (hg : 1 ≤ normalizer u g) (s : Finset E) (x : E → Ω) :
    ‖weight (overlay p u g s) x‖ ≤ c^s.card * weight (realLaw u g s) x := by
  rw [weight,norm_prod,weight,show c^s.card = ∏ i : E, if i ∈ s then c else 1 by
    simp,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  by_cases hi : i ∈ s
  · simpa [hi,overlay,realLaw] using hp i (x i)
  simp only [overlay,realLaw,ite_eq_right hi,one_mul,Complex.norm_real]
  exact le_of_eq (Real.norm_of_nonneg (div_nonneg (hu _) (zero_le_one.trans hg)))

theorem integral_scaled (u g : Ω → ℝ) (s : Finset E) (f : (E → Ω) → ℝ) :
    mean (fun x => dens (scaleDens u g s) univ x * f x) =
      ∑ x, weight (realLaw u g s) x * f x := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (x : E → Ω) : dens (scaleDens u g s) univ x =
      (Fintype.card Ω:ℝ)^(Fintype.card E) * weight (realLaw u g s) x := by
    simp only [dens,scaleDens,density,weight,realLaw]
    simp only [mul_div_assoc,prod_mul_distrib,prod_const,card_univ]
  simp only [mean,he,mul_assoc,← mul_sum,Fintype.card_fun,Nat.cast_pow,inv_mul_cancel_left₀
    (pow_ne_zero _ hn)]

variable {H : E → Finset V} {R : V → (E → Ω) → ℝ} {S : Finset V}

omit [Fintype Ω] [Nonempty Ω] [DecidableEq E] in
theorem test_norm (hg : ∀ z, 0 ≤ g z) (ε : ℝ) (H : E → Finset V) (S : Finset V)
    (R : V → (E → Ω) → ℝ) (x : E → Ω) :
    ε^S.card * ‖∏ i, selectSite (ref H g) (variation H g R) S i x‖ =
      ∏ i, test (fun i => Clock.center (Thin.incident H i) g) R ε S i x := by
  rw [norm_prod,show ε^S.card = ∏ i : V, if i ∈ S then ε else 1 by simp,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S
  · simp [h,selectSite,variation,liftSite,ref,test,← Complex.ofReal_sub,Real.norm_eq_abs]
  simp [h,selectSite,ref,test,Real.norm_of_nonneg (center_nn _ hg x)]

theorem limit_activity (hc : ∀ e, (H e).card = 2) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (hr : ∀ i, Uses (Thin.incident H i) (R i)) (hp : NormalAt p g)
    (hpu : ∀ e z, ‖p e z‖ ≤ c * u z) (hu : ∀ z, 0 ≤ u z) (hg : 1 ≤ normalizer u g)
    (hn : ∀ z, 0 ≤ g z) (he : 0 < ε) (hb : 1 ≤ c) {r : ℝ} (h₀ : 0 ≤ r)
    (hl : c^6 * r ≤ ε * LocalSum.budget)
    (h : mean (fun x => dens (scaleDens u g (touching H S)) univ x *
      ∏ i, test (fun i => Clock.center (Thin.incident H i) g) R ε S i x) ≤ r ^ S.card) :
    ‖activity H g p R S‖ ≤ LocalSum.budget ^ S.card := by
  let s := touching H S
  let q := overlay p u g s
  have hq : NormalAt q g := overlay_normal hp hg s
  have hh := block_marginal (ref_swap H g) (ref_uses H g) (variation_uses hr g)
    (normalized hc hp) (normalized hc hq) (S:=S)
    (fun i hi => funext fun z => (ite_eq_left hi).symm)
  rw [activity,hh,block,moment,eval]
  apply le_of_mul_le_mul_left _ (pow_pos he S.card)
  have hfinal : (c^6*r)^S.card ≤ ε^S.card * LocalSum.budget^S.card := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h₀) hl _
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_pos he _).le)
    (le_trans (b:=c^s.card * r^S.card) ?_ (le_trans ?_ hfinal))
  · rw [integral_scaled] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hb) s.card))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul,mul_left_comm]
    simp only [test_norm hn,← mul_assoc]
    refine mul_le_mul_of_nonneg_right (overlay_bound hpu hu hg s x) ?_
    exact prod_nonneg fun i _ => by
      unfold test
      split
      · positivity
      exact center_nn _ hn _
  rw [mul_pow,← pow_mul,Nat.mul_comm 6]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (spread hz S)) (pow_nonneg h₀ _)

end Tensor

end Phase
end Ohmic
