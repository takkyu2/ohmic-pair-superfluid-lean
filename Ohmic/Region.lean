module

public import Ohmic.Register

/-! Projection to exactly the observed edges of a set of sites. -/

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

variable {V E Ω : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {B n : ℕ} {H : E → Finset V} {A : E → V → ℤ}

def Linked (H : E → Finset V) (A : E → V → ℤ) := ∀ e v, A e v ≠ 0 ↔ v ∈ H e

def inner (H : E → Finset V) (A : E → V → ℤ) (u : Finset V)
    (e : touching H u) (v : u) := A e v

theorem inner_ne (ha : Linked H A) (u : Finset V) (e : touching H u) (m : Mark) :
    inc (inner H A u) e m ≠ 0 := by
  obtain ⟨v,hv⟩ := mem_touch.mp e.property
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
  exact fun h => mul_ne_zero (diff_ne m) ((ha _ _).mpr h₂)
    (congrFun h (⟨v,h₁⟩ : u))

omit [DecidableEq E] in
theorem incident_sum (ha : Linked H A) (v : V) (f : E → ℤ) :
    ∑ e, f e * A e v = ∑ e ∈ Thin.incident H v, f e * A e v := by
  rw [Thin.incident,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : v ∈ H e
  · rw [ite_eq_left he]
  simp [he,not_ne_iff.mp (mt (ha e v).mp he)]

omit [DecidableEq E] in
theorem uses_path (ha : Linked H A) (v : V) (f : Stream B n → Time B n → ℤ) :
    Uses (Thin.incident H v) (path A f v) := by
  intro x y h
  ext a
  unfold path
  rw [incident_sum ha,incident_sum ha]
  exact sum_congr rfl fun e he => by rw [h e he]

omit [DecidableEq E] in
theorem uses_bath (ha : Linked H A) (w C : ℝ) (t : Time B n → ℝ) (v : V) :
    Uses (Thin.incident H v) (bath A w C t v) := by
  intro x y h
  simp only [bath,uses_path ha v signal x y h]

theorem inner_path (ha : Linked H A) (u : Finset V) (v : u) (x : E → Stream B n)
    (f : Stream B n → Time B n → ℤ) :
    path (inner H A u) f v (Tensor.restrict (touching H u) x) = path A f v x := by
  ext a
  unfold path
  refine Eq.trans (Finset.sum_attach (touching H u) (fun e => f (x e) a * A e v)) ?_
  refine sum_subset (subset_univ _) fun e _ he => ?_
  have h : A e v = 0 := not_ne_iff.mp fun h' =>
    he (mem_touch.mpr ⟨v,mem_inter.mpr ⟨v.property,(ha _ _).mp h'⟩⟩)
  rw [h,mul_zero]

theorem inner_bath (ha : Linked H A) (u : Finset V) (w C : ℝ) (t : Time B n → ℝ)
    (x : E → Stream B n) :
    (∏ v : u, bath (inner H A u) w C t v (Tensor.restrict (touching H u) x)) =
      ∏ v ∈ u, bath A w C t v x := by
  conv_rhs => rw [← prod_attach]
  exact prod_congr rfl fun i _ => by simp only [bath,inner_path ha]

theorem touch_card (hz : ∀ v, (Thin.incident H v).card ≤ 6) {u : Finset V} (hu : u.card ≤ 7) :
    Fintype.card (touching H u) ≤ 42 := by
  rw [Fintype.card_coe]
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s:=u) (g:=fun _ => 6) fun i _ => hz i
  simp only [sum_const,smul_eq_mul] at h
  omega

variable [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} {π : Ω → Stream B n} {C J : ℝ}

/-- Forget any extra edge data after taking a patch, without changing the partition sum. -/
theorem push_thermal (ha : Linked H A) (u : Finset V) (w : ℝ)
    (t : Time B n → ℝ) (hp : ∀ y, ∑ z, p z * bit (π z = y) = weight C J y)
    (f : Record (touching H u) B n → ℝ) :
    mean (fun x => dens (density p) (touching H u) x * (∏ v ∈ u, bath A w C t v (π ∘ x)) *
      f (pack (π ∘ Tensor.restrict (touching H u) x))) =
      ∑ y, damped (inc (inner H A u)) w C J t y * f y := by
  let s := touching H u
  let g (y : s → Stream B n) := (∏ v : u, bath (inner H A u) w C t v y) * f (pack y)
  have he (x : E → Ω) : (∏ v ∈ u, bath A w C t v (π ∘ x)) *
      f (pack (π ∘ Tensor.restrict s x)) = g (π ∘ Tensor.restrict s x) := by
    rw [← inner_bath ha]
    rfl
  refine Eq.trans ?_ ((mean_push s p (fun z => g (π ∘ z))).trans ((product_push hp g).trans ?_))
  · exact congrArg mean (funext fun x => (mul_assoc ..).trans (congrArg (_ * ·) (he x)))
  conv_rhs => rw [← Equiv.sum_comp pack]
  exact sum_congr rfl fun y _ => by simp only [g,damped_pack,mul_assoc]

end Clock

end Phase
end Ohmic
