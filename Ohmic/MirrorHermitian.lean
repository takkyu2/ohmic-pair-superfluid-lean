module

public import Ohmic.MirrorMarker

/-! A matrix for each recorded occupation and one Hermitian sum for the remaining slots. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} [Fintype V] {M k n : ℕ} (D E : Data V M)

omit [Fintype V] in
theorem paint_rev (m : Duo V M) (a b : Arc V) :
    paint m (reverseArc a) (reverseArc b) = paint m a b := by
  cases a <;> cases b <;> simp [paint,reverseArc]

theorem idle_off (n : ℕ) {m z : Duo V M} (h : m ≠ z) :
    stroke D n none m.1 z.1 * stroke E n none m.2 z.2 = 0 := by
  by_cases h₁ : m.1 = z.1
  · exact mul_eq_zero_of_right _ (stroke_off E n (fun h₂ => h (Prod.ext h₁ h₂)))
  exact mul_eq_zero_of_left (stroke_off D n h₁) _

theorem marker_herm (hd : herm D) (he : herm E) (n : ℕ) (c : Color V M) :
    (marker D E n c).IsHermitian := by
  have hi : Function.Involutive (reverseArc (V:=V)) := by
    rintro (_|⟨i,j⟩) <;> rfl
  apply Matrix.ext
  intro m z
  simp only [marker,Matrix.conjTranspose_apply,Matrix.of_apply,star_sum]
  symm
  refine Fintype.sum_equiv hi.toPerm _ _ fun a => ?_
  refine Fintype.sum_equiv hi.toPerm _ _ fun b => ?_
  change _ = star (if paint z (reverseArc a) (reverseArc b) = c then
    stroke D n (reverseArc a) z.1 m.1 * stroke E n (reverseArc b) z.2 m.2 else 0)
  rw [paint_rev,apply_ite star,star_mul,stroke_rev D hd,stroke_rev E he,star_zero,mul_comm]
  by_cases h : m = z
  · subst z; rfl
  by_cases h₀ : a = none ∧ b = none
  · obtain ⟨rfl,rfl⟩ := h₀
    simp [idle_off D E n h, mul_comm]
  simp [paint,h₀,mul_comm]

end Ohmic.Mirror
