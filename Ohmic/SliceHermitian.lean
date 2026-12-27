module

public import Ohmic.SliceMatrix

/-! Hermitian finite clock steps and the exact no-hop diagonal. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

theorem piece_rev (ht : ∀ e, D.t e.swap = D.t e) (ha : ∀ e, D.a e.swap = -D.a e)
    (b : Arc V) (m z : State V M) :
    star (piece D n (reverseArc b) z m) = piece D n b m z := by
  have e : unpack m = unpack z + change (reverseArc b) ↔ unpack z = unpack m + change b := by
    rw [back,← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  simp only [piece,Matrix.of_apply,e]
  split
  · rename_i h
    cases b with
    | none =>
      have hm : z = m := by
        simpa [change] using congrArg (pack M) h
      subst z
      simp [reverseArc,localWeight,is_valid,amplitude,← Complex.exp_conj]
    | some b =>
      by_cases hb : b.1 = b.2
      · simp [reverseArc,localWeight,is_valid,amplitude,hb]
      have hp := tip_swap hb (show unpack z = unpack m + jump b from h)
      simp [reverseArc,localWeight,is_valid,amplitude,hb,Ne.symm hb,price,ht,ha,hp,
        ← Complex.exp_conj]
  · exact star_zero _

theorem hermitian (ht : ∀ e, D.t e.swap = D.t e) (ha : ∀ e, D.a e.swap = -D.a e)
    (n : ℕ) : (step D n).IsHermitian := by
  have hinv : Function.Involutive (reverseArc (V := V)) := by
    rintro (_|⟨i,j⟩) <;> rfl
  apply Matrix.ext
  intro m z
  simp only [step,Matrix.conjTranspose_apply,Matrix.sum_apply,Matrix.smul_apply,star_sum]
  symm
  refine Fintype.sum_equiv hinv.toPerm _ _ fun b => ?_
  change _ = star (_ • piece D n (reverseArc b) z m)
  rw [smul_eq_mul,smul_eq_mul,star_mul,piece_rev D ht ha,mul_comm]
  cases b <;> simp [reverseArc]

theorem diagonal (n : ℕ) (m : State V M) :
    step D n m m = (Real.exp (-(D.β * D.U m / n)):ℂ) := by
  rw [step,Matrix.sum_apply,Fintype.sum_option]
  have z (e : V × V) : piece D n (some e) m m = 0 := by
    by_cases h : e.1 = e.2
    · simp [piece,localWeight,amplitude,h]
    have hx : unpack m ≠ unpack m + change (some e) := by
      intro hf
      simpa [change,jump,h,Ne.symm h] using congrFun hf e.1
    simp [piece,hx]
  simp only [Matrix.smul_apply,z,smul_zero,sum_const_zero,add_zero]
  simp [piece,change,localWeight,is_valid,price,amplitude]

end Ohmic.Slice
