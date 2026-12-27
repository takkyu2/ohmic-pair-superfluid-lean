module

public import Ohmic.HardMixed

/-! Comparing the two trial states with the original spin sector, edge by edge. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ} {x y : Basis V (equal k)} {f : Basis V (equal k) → ℝ}
  {r : V → ℝ} {i j : V}

theorem diff_formula (x : Basis V n) (i j : V) :
    different x i j = N x true i + N x true j - 2*N x true i*N x true j := by
  unfold N different
  cases x.val true i <;> cases x.val true j <;> norm_num

theorem sum_diff (h : Same x y) (i j : V) :
    different (duplicate y true x) i j + different (duplicate y false x) i j =
      totalAt x i + totalAt x j - totalAt x i * totalAt x j - spin y i * spin y j := by
  have h₁ (l) : N (duplicate y true x) true l = (totalAt x l + spin y l)/2 := by
    have hh := duplicate_number h true l
    simp only [orient,ite_true] at hh
    linarith
  have h₂ (l) : N (duplicate y false x) true l = (totalAt x l - spin y l)/2 := by
    have hh := duplicate_number h false l
    simp only [orient,Bool.false_eq_true,ite_false] at hh
    linarith
  rw [diff_formula,diff_formula,h₁,h₁,h₂,h₂]
  ring

theorem mobile_values (hm : mobile x i j) :
    spin x i = 0 ∧ spin x j = 0 ∧ x.val true i ≠ x.val true j := by
  rcases hm with ⟨⟨a,b⟩,c,d⟩|⟨⟨a,b⟩,c,d⟩ <;> simp [spin,N,a,b,c,d]

theorem mobile_outside (h : Same x y) (hm : mobile x i j) :
    spin y i = 0 ∧ spin y j = 0 := by
  obtain ⟨h1,h2,_⟩ := mobile_values hm
  exact ⟨by nlinarith [h i],by nlinarith [h j]⟩

namespace Recolor
variable (h : Recolor r y f)
include h

theorem move_ge (s : Bool) (i j : V) :
    oldMove f i j ≤ move (push y s f) i j := by
  have hn := (h.pure s).1
  unfold move
  simp only [mul_left_comm (different _ i j) (push y s f _)]
  rw [pushed y s f (fun z => different z i j * push y s f (both z i j))]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp := mul_nonneg (h.nn x)
    (mul_nonneg (diff_range (duplicate y s x) i j).1 (hn (both (duplicate y s x) i j)))
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hm : mobile x i j
  · rw [ite_eq_left hm]
    by_cases ht : f (both x i j) = 0
    · rw [ht,mul_zero]; exact hp
    obtain ⟨hi,hj⟩ := mobile_outside (h.same hx) hm
    have he : different (duplicate y s x) i j = 1 := by
      simp [different,duplicate_val (h.same hx),paint,hi,hj,(mobile_values hm).2.2]
    rw [he,one_mul,← duplicate_both (h.same hx) (h.same ht) hi hj,h.on_image s ht]
  rw [ite_eq_right hm]
  exact hp

theorem diag_sum (i j : V) :
    diag (push y true f) i j + diag (push y false f) i j =
      oldDiag f i j + (r i*r j-spin y i*spin y j)*scalarNorm f := by
  rw [h.diag_push,h.diag_push,oldDiag,scalarNorm,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  rw [← add_mul,sum_diff (h.same hx),costDiff,h.block x hx]
  ring

theorem bond_sum (i j : V) :
    oldDiag f i j + 2*oldMove f i j + (r i*r j-spin y i*spin y j)*scalarNorm f ≤
      bond (push y true f) i j + bond (push y false f) i j := by
  unfold bond
  linarith only [h.diag_sum i j,h.move_ge true i j,h.move_ge false i j]

end Recolor

end Ohmic.Fock.Hard
