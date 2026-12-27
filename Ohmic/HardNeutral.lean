module

public import Ohmic.HardRows

/-! Neutrality determines the second jump, including its species and direction. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

def revertDir (s r : Bool) (i j : V) := if r = s then j else i

omit [Fintype V] in
theorem endpoints {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ∀ l, point a l - point b l = point c l - point d l) :
    a = c ∧ b = d := by
  have h₁ := h a
  have h₂ := h b
  unfold point at h₁ h₂
  by_cases h : a = c
  · subst c
    refine ⟨rfl,?_⟩
    by_contra h'
    have he : d ≠ b := Ne.symm h'
    simp [hab,he] at h₂
  by_cases e : d = a <;> norm_num [Ne.symm hab,Ne.symm h,e] at h₁

theorem spin_return {x : Basis V n} {s r : Bool} {i j k l : V} (h : live x s i j)
    (h' : live (change x s i j) r k l) :
    spin x = spin (change (change x s i j) r k l) ↔
      (k = revertDir s r i j ∧ l = revertDir s r j i) := by
  have h1 : start s i j ≠ stop s i j := by
    cases s <;> simp [start,stop,h.ne,h.ne.symm]
  have h2 : stop r k l ≠ start r k l := by
    cases r <;> simp [start,stop,h'.ne,h'.ne.symm]
  constructor
  · intro e
    have he := endpoints h1 h2 (fun v => by
      linarith only [delta h v,delta h' v,congrFun e v])
    cases s <;> cases r <;> simp [start,stop,revertDir] at he ⊢ <;> grind
  rintro ⟨rfl,rfl⟩
  funext v
  have h3 := delta h v
  have h4 := delta h' v
  cases s <;> cases r <;> simp [start,stop,revertDir] at * <;> linarith only [h3,h4]

def both (x : Basis V n) (i j : V) := change (change x true i j) false i j

theorem both_val (x : Basis V n) (i j : V) (s : Bool) (a : V) :
    (both x i j).val s a = x.val s (Equiv.swap i j a) := by cases s <;> simp [both,change]

theorem both_eq (x : Basis V n) (s : Bool) (i j : V) :
    change (change x s i j) (!s) i j = both x i j := by
  apply Subtype.ext
  funext r a
  cases r <;> cases s <;> simp [both,change]

theorem back_one {x : Basis V n} {s r : Bool} {i j : V} (h : live x s i j)
    (f : Basis V n → ℝ) :
    (∑ k, ∑ l, factor J (change x s i j) r k l *
      (if spin x = spin (change (change x s i j) r k l)
        then f (change (change x s i j) r k l) else 0)) =
    factor J (change x s i j) r (revertDir s r i j) (revertDir s r j i) *
      f (change (change x s i j) r (revertDir s r i j) (revertDir s r j i)) := by
  have eq (k l) : factor J (change x s i j) r k l *
      (if spin x = spin (change (change x s i j) r k l)
        then f (change (change x s i j) r k l) else 0) =
      if k = revertDir s r i j ∧ l = revertDir s r j i then
        factor J (change x s i j) r k l * f (change (change x s i j) r k l) else 0 := by
    by_cases ha : live (change x s i j) r k l
    · simp only [spin_return h ha,mul_ite,mul_zero]
    simp [factor,ha]
  simp_rw [eq,ite_and]
  simp

def second (x : Basis V n) (s : Bool) (i j : V) (f : Basis V n → ℝ) :=
  f x + if live x (!s) i j then f (both x i j) else 0

theorem back_both (hg : Graph J) (x : Basis V n) (s : Bool) (i j : V) (f : Basis V n → ℝ) :
    factor J x s i j * (∑ y, hopping J (change x s i j) y *
      (if spin x = spin y then f y else 0)) =
    factor J x s i j * second x s i j f := by
  by_cases h : live x s i j
  · rw [row]
    have hb (r : Bool) := back_one (J:=J) (r:=r) h f
    simp_rw [hb]
    have he (g : Bool → ℝ) : (∑ r, g r) = g s + g (!s) := by
      cases s <;> simp [add_comm]
    rw [he]
    have hf : live (change x s i j) (!s) i j ↔ live x (!s) i j := by simp [live]
    rcases hg.bin i j with h0|h0 <;>
      simp [revertDir,reverse,both_eq,factor,h,hf,hg.sym j i,h0,second,ite_mul]
  simp [factor,h]

theorem neutral_row (hg : Graph J) (x : Basis V n) (f : Basis V n → ℝ) :
    (∑ m, ∑ y, (model J n).neutral m x y * f y) =
    ∑ s, ∑ i, ∑ j, factor J x s i j * second x s i j f := by
  let g (m : Basis V n) := ∑ y, hopping J m y * if spin x = spin y then f y else 0
  calc
    _ = ∑ m, hopping J x m * g m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hopping_sym hg x m]
      unfold g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : spin x = spin y <;> simp [neutral,model,block,h,mul_assoc]
    _ = _ := by
      rw [row]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => back_both hg x s i j f

def two (J : V → V → ℝ) (x y : Basis V n) (s : Bool) (i j : V) :=
  factor J x s i j * second x s i j (point y)

def pairKernel (J : V → V → ℝ) (x y : Basis V n) := ∑ s, ∑ i, ∑ j, two J x y s i j

theorem pairKernel_eq (hg : Graph J) (x y : Basis V n) :
    (∑ m, (model J n).neutral m x y) = pairKernel J x y := by
  simpa [point,pairKernel,two,mul_ite] using neutral_row hg x (point y)

theorem scalarKernel_eq (hg : Graph J) (u : ℝ) (x y : Basis V n) :
    (model J n).scalarK u x y = (if x=y then u*pairs x else 0) - pairKernel J x y := by
  rw [scalarK,pairKernel_eq hg]
  by_cases h : x=y <;> simp [h,model]

theorem form_expansion (hg : Graph J) (f : Basis V n → ℝ) :
    (model J n).scalarHop f = ∑ x, f x *
      ∑ s, ∑ i, ∑ j, factor J x s i j * second x s i j f := by
  unfold scalarHop
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← neutral_row hg]
  simp only [Finset.mul_sum,mul_left_comm (f x)]

end Ohmic.Fock.Hard
