module

public import Ohmic.Independent

/-! Private-coordinate integration and weighted Cauchy–Schwarz on finite product spaces. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E V Ω : Type} [DecidableEq E] [Fintype E] [Fintype Ω] [Nonempty Ω]
  {s t : Finset E} {f g : (E → Ω) → ℝ}

omit [Nonempty Ω] in
theorem pull_left (hf : Uses t f) (h : Disjoint t s) (g : (E → Ω) → ℝ) (x : E → Ω) :
    smooth s (fun y => f y * g y) x = f x * smooth s g x := by
  simp only [smooth,hf.left h,meanL]

omit [Nonempty Ω] in
theorem pull_right (hg : Uses t g) (h : Disjoint t s) (f : (E → Ω) → ℝ) (x : E → Ω) :
    smooth s (fun y => f y * g y) x = smooth s f x * g x := by
  simp only [smooth,hg.left h,meanR]

omit [Nonempty Ω] in
theorem smooth_mono (s : Finset E) (h : ∀ x, f x ≤ g x) (x : E → Ω) :
    smooth s f x ≤ smooth s g x := mean_mono fun _ => h _

theorem smooth_nn (s : Finset E) (h : ∀ x, 0 ≤ f x) (x : E → Ω) :
    0 ≤ smooth s f x := mean_lower fun _ => h _

omit [Nonempty Ω] in
theorem smooth_const (hf : Uses t f) (h : t ⊆ s) (x : E → Ω) :
    smooth s f x = mean f := by simp only [smooth,hf.right h]

omit [Nonempty Ω] in
theorem smooth_mul (s : Finset E) (c : ℝ) (f : (E → Ω) → ℝ) (x : E → Ω) :
    smooth s (fun y => c * f y) x = c * smooth s f x := meanL _ _

omit [Nonempty Ω] in
theorem smooth_add (s : Finset E) (f g : (E → Ω) → ℝ) (x : E → Ω) :
    smooth s (fun y => f y + g y) x = smooth s f x + smooth s g x := by
  simp only [smooth,mean,sum_add_distrib,mul_add]

omit [Nonempty Ω] in
theorem square_paid (s : Finset E) (f g : (E → Ω) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (x : E → Ω) :
    smooth s (fun y => f y * g y) x ^ 2 ≤
      smooth s f x * smooth s (fun y => f y * g y ^ 2) x := by
  unfold smooth mean
  rw [mul_pow,mul_mul_mul_comm ((Fintype.card (E → Ω):ℝ)⁻¹),← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun y => Real.sqrt (f (mix s x y))) (fun y => Real.sqrt (f (mix s x y)) * g (mix s x y))
  simpa only [← mul_assoc,← sq,Real.sq_sqrt (hf _),mul_pow] using hh

variable [DecidableEq V]

/-- Integrate the private coordinates of each block before contracting its boundary.
The sets t i need not be disjoint, only the private sets s i must be unobserved elsewhere. -/
theorem integrate_private {F : V → (E → Ω) → ℝ} {t s : V → Finset E}
    (hf : ∀ i, Uses (t i) (F i)) (hd : ∀ i j, i ≠ j → Disjoint (t j) (s i))
    (u : Finset V) :
    mean (fun y => ∏ i ∈ u, F i y) =
      mean (fun y => ∏ i ∈ u, smooth (s i) (F i) y) := by
  suffices h : ∀ v : Finset V, v ⊆ u →
      mean (fun y => ∏ i ∈ u, F i y) =
        mean (fun y => ∏ i ∈ u, if i ∈ v then smooth (s i) (F i) y else F i y) by
    refine (h u (Subset.refl _)).trans (congrArg mean (funext fun y => ?_))
    exact prod_congr rfl fun i hi => ite_eq_left hi
  intro v hv
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    have hu := hv (mem_insert_self i v)
    rw [ih ((subset_insert ..).trans hv)]
    let A j y := if j ∈ v then smooth (s j) (F j) y else F j y
    let G y := ∏ j ∈ u.erase i, A j y
    have hg : Uses ((u.erase i).biUnion t) G := by
      apply Uses.prod
      intro j _
      unfold A
      by_cases h : j ∈ v
      · simp only [h,↓reduceIte]
        exact ((hf j).smooth (t:=s j)).mono sdiff_subset
      simp only [h,↓reduceIte]
      exact hf j
    have hd' : Disjoint ((u.erase i).biUnion t) (s i) := by
      refine disjoint_left.mpr fun e he he' => ?_
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (hd i j (mem_erase.mp hj).1.symm) h he'
    have h₁ (y : E → Ω) : (∏ j ∈ u, A j y) = F i y * G y := by
      rw [← mul_prod_erase _ _ hu]
      simp [A,hi,G]
    have h₂ (y : E → Ω) :
        (∏ j ∈ u, if j ∈ insert i v then smooth (s j) (F j) y else F j y) =
          smooth (s i) (F i) y * G y := by
      rw [← mul_prod_erase _ _ hu,ite_eq_left (mem_insert_self i v)]
      exact congrArg _ (prod_congr rfl fun j hj => by simp [A,(mem_erase.mp hj).1])
    change mean (fun y => ∏ j ∈ u, A j y) = _
    simp only [h₁,h₂]
    rw [← smooth_mean (s i) (fun y => F i y * G y)]
    exact congrArg mean (funext fun y => pull_right hg hd' _ y)

end Tensor

end Phase
end Ohmic
