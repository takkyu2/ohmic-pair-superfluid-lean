module

public import Ohmic.Shade

/-! Uniform numerical tolerances for the integrated error at a center. -/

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

variable {E Ω I : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
    [Fintype I] {p g f : Ω → ℝ} {s : Finset E} {σ : Ω → Finset I}
    {η r M δ L U D : ℝ}

def shortfall (s : Finset E) (f g : Ω → ℝ) (σ : Ω → Finset I) (η : ℝ) (x : E → Ω) :=
  center s f x - gate s g σ η x

omit [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] [Fintype I] in
theorem shortfall_uses (s : Finset E) (f g : Ω → ℝ) (σ : Ω → Finset I) (η : ℝ) :
    Uses s (shortfall s f g σ η) :=
  fun x y h => congrArg₂ (· - ·) (center_uses s f x y h) (gate_uses s g σ η x y h)

omit [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] [Fintype I] in
theorem shortfall_nn (hg : ∀ z, 0 ≤ g z) (h : ∀ z, g z ≤ f z)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (s : Finset E) (σ : Ω → Finset I) (x : E → Ω) :
    0 ≤ shortfall s f g σ η x :=
  sub_nonneg.mpr ((gate_sandwich hg hη hη' s σ x).2.trans (center_le s hg h x))

theorem deficit (hp : ∀ z, 0 ≤ p z) (hg : ∀ z, 0 ≤ g z) (h : ∀ z, g z ≤ f z)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hσ : spreadOut p g σ r) (hz : s.card ≤ 6)
    (hm : 1 ≤ M) (hl : 1 ≤ L) (hl' : L ≤ normalizer p g) (hu : normalizer p f ≤ U)
    (hd : (Fintype.card I : ℝ)*36*r^2 ≤ D) (hd' : D ≤ 1)
    (hroot : ∑ z, p z * Real.sqrt (f z) ≤ M) {a : ℝ} (ha : 0 < a) :
    funds p s (shortfall s f g σ η) ≤
      a * M^6 + (a^2)⁻¹ * (U ^ s.card - η^2 * (1-D) * L ^ s.card) := by
  have hf (z) := (hg z).trans (h z)
  have hh (x : E → Ω) := interpolate ha (gate_sandwich hg hη hη' s σ x).1
    ((gate_sandwich hg hη hη' s σ x).2.trans (center_le s hg h x))
  have hl₀ := zero_le_one.trans hl
  have hz' := gate_bound hp (hl.trans hl') hσ hz η
  have hlb : η^2 * (1-D) * L ^ s.card ≤ funds p s (fun x => gate s g σ η x ^ 2) :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hd _) (sq_nonneg _))
      (pow_le_pow_left₀ hl₀ hl' _) (pow_nonneg hl₀ _) (mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (hd.trans hd')))) hz'
  unfold shortfall
  refine (funds_mono hp hh).trans ?_
  rw [funds_add,funds_mul,funds_mul,funds_root p hf,funds_sub,funds_sq]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le)
    (mul_le_mul_of_nonneg_left (sub_le_sub ?_ hlb) (by positivity))
  · exact (pow_le_pow_left₀ (sum_nonneg fun z _ => mul_nonneg (hp z)
      (Real.sqrt_nonneg _)) hroot _).trans (pow_le_pow_right₀ hm hz)
  exact pow_le_pow_left₀ (sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _)) hu _

/-- Open numerical tolerances, chosen before the number of sites. -/
def fits (M δ L U η D : ℝ) :=
  1 ≤ L ∧ D ≤ 1 ∧ ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, m ≤ 6 →
    a * M^6 + (a^2)⁻¹ * (U^m - η^2 * (1-D) * L^m) ≤ δ

theorem fits_near (hm : 1 ≤ M) (hδ : 0 < δ) {Z : ℝ} (hz : 1 < Z) :
    ∀ᶠ z : ℝ in 𝓝 (0:ℝ), fits M δ (Z-z) (Z+z) (1-z) z := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  let a := δ / (2*M^6)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a*M^6 < δ := by
    unfold a
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hδ (pow_pos hm' 6)]
  have he (m : ℕ) : ∀ᶠ z : ℝ in 𝓝 0, a*M^6 + (a^2)⁻¹ *
      ((Z+z)^m - (1-z)^2 * (1-z) * (Z-z)^m) ≤ δ := by
    let f (z : ℝ) := a*M^6 + (a^2)⁻¹ * ((Z+z)^m - (1-z)^2 * (1-z) * (Z-z)^m)
    have hc : Continuous f := by unfold f; fun_prop
    have h₀ : f 0 < δ := by simpa [f] using ha'
    exact (hc.continuousAt.eventually (gt_mem_nhds h₀)).mono fun z hz => le_of_lt hz
  filter_upwards [gt_mem_nhds (show (0:ℝ) < Z-1 by linarith),gt_mem_nhds (zero_lt_one (α:=ℝ)),
    (eventually_all_finite (Set.finite_Iic 6)).mpr (fun m _ => he m)] with z hz' hz'' h
  exact ⟨by linarith,le_of_lt hz'',a,ha,fun m hm => h m hm⟩

end Clock

end Phase
end Ohmic
