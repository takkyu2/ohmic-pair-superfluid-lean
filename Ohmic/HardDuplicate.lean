module

public import Ohmic.HardSigning

/-! Replace the singles by pairs and holes according to either of the two optimized colours. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ} {x y z : Basis V (equal k)} {i j : V}

def singles (x : Basis V n) : Set V := {i | spin x i ≠ 0}

def totalAt (x : Basis V n) (i : V) := N x true i + N x false i

def orient (s : Bool) (a : ℝ) := if s then a else -a

def paint (y : Basis V n) (s : Bool) (x : Basis V n) (i : V) :=
  if spin y i = 0 then x.val true i else y.val s i

def Same (x y : Basis V n) := ∀ i, spin x i ^ 2 = spin y i ^ 2

theorem paint_eq (h : Same x y) (s : Bool) (i : V) :
    2*((paint y s x i).toNat:ℝ) = totalAt x i + orient s (spin y i) := by
  have hx := h i
  by_cases he : spin y i = 0
  · have hz : spin x i = 0 := by rw [he] at hx; nlinarith
    rw [paint,ite_eq_left he,he]
    change 2*N x true i = totalAt x i + orient s 0
    simp only [totalAt,orient,neg_zero,ite_self,add_zero]
    unfold spin at hz
    linarith
  rw [paint,ite_eq_right he]
  have hv := (spin_values y i).resolve_left he
  rw [hv] at hx
  have one (z : Basis V (equal k)) (hz : spin z i ^ 2 = 1) : totalAt z i = 1 := by
    unfold spin at hz
    unfold totalAt
    rcases N_bits z true i with t|t <;> rcases N_bits z false i with a|a <;>
      (rw [t,a] at hz ⊢; norm_num at *)
  change 2*N y s i = totalAt x i + orient s (spin y i)
  rw [one x hx]
  have hy := one y hv
  unfold totalAt at hy
  cases s <;> simp only [orient,spin,Bool.false_eq_true,ite_true,ite_false] <;> linarith

theorem count_total (x : Basis V (equal k)) :
    ∑ i, totalAt x i = 2 * (k:ℝ) := by
  simp only [totalAt,Finset.sum_add_distrib,count,equal]
  ring

theorem paint_count (h : Same x y) (s : Bool) : ∑ i, (paint y s x i).toNat = k := by
  have hh : ∑ i, orient s (spin y i) = 0 := by
    cases s <;> simp [orient,balanced]
  have he : 2*(∑ i, ((paint y s x i).toNat:ℝ)) = 2*k := by
    rw [Finset.mul_sum,Finset.sum_congr rfl (fun i _ => paint_eq h s i),
      Finset.sum_add_distrib,count_total,hh,add_zero]
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)

def duplicate (y : Basis V (equal k)) (s : Bool) (x : Basis V (equal k)) : Basis V (equal k) :=
  if h : Same x y then ⟨fun _ => paint y s x, funext fun _ => paint_count h s⟩ else x

theorem duplicate_val (h : Same x y) (s r : Bool) (i : V) :
    (duplicate y s x).val r i = paint y s x i := by
  rw [duplicate,dite_eq_left h]

theorem duplicate_number (h : Same x y) (s : Bool) (i : V) :
    2*N (duplicate y s x) true i = totalAt x i + orient s (spin y i) := by
  rw [N,duplicate_val h,paint_eq h]

theorem duplicate_paired (h : Same x y) (s : Bool) : Paired (duplicate y s x) :=
  fun i => (duplicate_val h s true i).trans (duplicate_val h s false i).symm

theorem N_injective {x z : Basis V n} (s : Bool) (i : V)
    (h : N x s i = N z s i) : x.val s i = z.val s i := by
  unfold N at h
  cases hx : x.val s i <;> cases hz : z.val s i <;> simp [hx,hz] at h ⊢

theorem duplicate_inj {s : Bool} (hx : Same x y) (hz : Same z y) (h : spin x = spin z)
    (he : duplicate y s x = duplicate y s z) : x=z := by
  apply Subtype.ext
  funext r i
  have ht := duplicate_number hx s i
  rw [he,duplicate_number hz] at ht
  have hm := congrFun h i
  unfold totalAt at ht
  unfold spin at hm
  apply N_injective
  cases r <;> linarith only [ht,hm]

theorem duplicate_both (hx : Same x y) (hz : Same (both x i j) y)
    (hi : spin y i = 0) (hj : spin y j = 0) (s : Bool) :
    duplicate y s (both x i j) = both (duplicate y s x) i j := by
  apply Subtype.ext
  funext r l
  rw [duplicate_val hz,both_val,duplicate_val hx,paint,paint,both_val]
  by_cases h : l=i
  · subst l; simp [hi,hj]
  by_cases h' : l=j
  · subst l; simp [hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

end Ohmic.Fock.Hard
