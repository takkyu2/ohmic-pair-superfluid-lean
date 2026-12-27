module

public import Ohmic.Ticks

/-! Two endpoint classes for charged excursions, with no bound on charge space. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {A G X : Type} [Fintype A] [Fintype X] [AddCommGroup G] [DecidableEq G]

def flag (b : Bool) (z : G) := if b then bit (z ≠ 0) else bit (z = 0)
def tax (l : ℝ) (b : Bool) := if b then l else 1
def mult (u v l : ℝ) := 1 + v + u*l

omit [DecidableEq G] in
theorem flag_nn (b : Bool) (z : G) : 0 ≤ flag b z := by
  cases b <;> exact bit_nn _

omit [DecidableEq G] in
theorem flag_split (z : G) : flag false z + flag true z = 1 := by
  by_cases h : z = 0 <;> simp [flag,bit,h]

theorem tax_nn {l : ℝ} (hl : 0 ≤ l) (b : Bool) : 0 ≤ tax l b := by cases b <;> simp [tax,hl]

/-- The mass of zero-increment ticks includes the idle clock. A nontrivial
zero increment requires at least two marks, hence the separate parameter v. -/
structure Rates (D : A → G) (p : A → ℝ) (r u v l : ℝ) : Prop where
  pos : ∀ a, 0 ≤ p a
  hit : ∑ a, p a * bit (D a ≠ 0) ≤ u
  stay : ∑ a, p a * bit (D a = 0) ≤ 1 + v
  nonneg : 0 ≤ r
  up : 0 ≤ u
  vp : 0 ≤ v
  lp : 0 ≤ l
  gap : u*r + (1+v+u)*r*l ≤ l

variable {D : A → G} {p : A → ℝ} {r u v l : ℝ}

def walk (r u v : ℝ) (b : Bool) (z : Bool) :=
  if b then (if z then (1+v+u)*r else u*r)
  else (if z then u else 1+v)

namespace Rates

theorem mass (h : Rates D p r u v l) : ∑ a, p a ≤ 1 + v + u := by
  have hh := add_le_add h.stay h.hit
  rw [← sum_add_distrib] at hh
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun i _ => by by_cases hi : D i = 0 <;> simp [bit,hi]

omit [DecidableEq G] in
theorem walk_nonneg (h : Rates D p r u v l) (b z : Bool) : 0 ≤ walk r u v b z := by
  have := h.up
  have := h.vp
  have := h.nonneg
  cases b <;> cases z <;> simp only [walk,Bool.false_eq_true,↓reduceIte] <;> positivity

omit [DecidableEq G] in
theorem walk_le (h : Rates D p r u v l) (b : Bool) :
    walk r u v b false + walk r u v b true*l ≤ mult u v l * tax l b := by
  cases b
  · simp [walk,mult,tax]
  simp only [walk,tax,Bool.false_eq_true,↓reduceIte]
  exact h.gap.trans (le_mul_of_one_le_left h.lp (by
    unfold mult
    linarith [h.vp,mul_nonneg h.up h.lp]))

theorem pass (h : Rates D p r u v l) (b : Bool) (z : G) :
    ∑ a, p a * stepWeight r (z + D a) * flag b (z + D a) ≤
      flag false z * walk r u v b false + flag true z * walk r u v b true := by
  by_cases hz : z = 0
  · subst z
    simp only [flag,bit_true trivial,bit_false (not_not.mpr (rfl : (0:G) = 0)),
      one_mul,zero_mul,add_zero,zero_add,Bool.false_eq_true,↓reduceIte]
    cases b
    · refine le_trans (sum_le_sum fun i _ => ?_) h.stay
      by_cases hi : D i = 0 <;> simp [hi,bit,stepWeight]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.hit h.nonneg)
    rw [sum_mul]
    exact sum_le_sum fun i _ => by by_cases hi : D i = 0 <;> simp [hi,bit,stepWeight]
  cases b
  · simp only [flag,walk,bit_false hz,bit_true hz,zero_mul,one_mul,zero_add,
      Bool.false_eq_true,↓reduceIte]
    refine le_trans (sum_le_sum fun i _ => ?_) h.hit
    by_cases hi : z + D i = 0
    · have hn : D i ≠ 0 := fun he => hz (by simpa [he] using hi)
      simp [stepWeight,bit,hi,hn]
    rw [bit_false hi,mul_zero]
    exact mul_nonneg (h.pos _) (bit_nn _)
  simp only [flag,walk,bit_false hz,bit_true hz,zero_mul,one_mul,zero_add,
    Bool.false_eq_true,↓reduceIte]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.mass h.nonneg)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : z + D i = 0
  · simp [bit,hi,mul_nonneg (h.pos _) h.nonneg]
  simp [stepWeight,bit,hi]

theorem extend (h : Rates D p r u v l) (b : Bool) {w : X → ℝ} {z : X → G} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ x, 0 ≤ w x)
    (hi : ∀ a, ∑ x, w x * flag a (z x) ≤ c * tax l a) :
    ∑ x, ∑ i, w x * (p i * stepWeight r (z x + D i)) * flag b (z x + D i) ≤
      c * mult u v l * tax l b := by
  have h₁ := mul_le_mul_of_nonneg_right (hi false) (h.walk_nonneg b false)
  have h₂ := mul_le_mul_of_nonneg_right (hi true) (h.walk_nonneg b true)
  have h₃ := mul_le_mul_of_nonneg_left (h.walk_le b) hc
  have h₄ := sum_le_sum (s:=Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h.pass b (z x)) (hw x)
  simp only [mul_add,← mul_assoc,mul_sum,sum_add_distrib,← sum_mul] at h₄
  simp only [tax,Bool.false_eq_true,↓reduceIte,mul_one] at h₁ h₂
  refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
  · simpa only [mul_assoc] using h₄
  linarith only [h₃]

end Rates

end Clock

end Phase
end Ohmic
