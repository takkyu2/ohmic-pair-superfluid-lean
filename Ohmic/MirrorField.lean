module

public import Ohmic.MirrorWords

/-! Self-interactions along half words and the reflected cross term. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

variable {X V S : Type} {k n : ℕ}

variable [Fintype V]

/-- The distance uses the slot number. Scaling by the mesh belongs to the kernel. -/
def field (K : V → ℝ → ℝ) (Q : V → X → ℝ) (x : Word X k) :=
  ∑ v, ∑ i, ∑ j, K v (gap i j) * Q v (x i) * Q v (x j)

def crossing (K : V → ℝ → ℝ) (Q : V → X → ℝ) (x y : Word X k) :=
  ∑ v, ∑ i, ∑ j, K v (gap (left i) (right j)) * Q v (x i) * Q v (y j)

def weight (K : V → ℝ → ℝ) (Q : V → X → ℝ) (d : X → ℝ) (x : Word X k) :=
  Real.exp ((∑ i, d (x i)) + field K Q x)

theorem field_join (K : V → ℝ → ℝ) (Q : V → X → ℝ) (x y : Word X k) :
    field K Q (join x y) = field K Q x + field K Q y + 2*crossing K Q x y := by
  simp only [field,crossing,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  let f (i j : Fin (k+k)) := K v (gap i j) * Q v (join x y i) * Q v (join x y j)
  have hs (i j) : f i j = f j i := by
    unfold f
    rw [gap_symm i]
    ring
  simpa only [f,gap_left,gap_right,join_left,join_right,mul_sum,← sum_add_distrib] using
    paired_square f hs

theorem weight_join (K : V → ℝ → ℝ) (Q : V → X → ℝ) (d : X → ℝ) (x y : Word X k) :
    weight K Q d (join x y) =
      weight K Q d x * weight K Q d y * Real.exp (2*crossing K Q x y) := by
  unfold weight
  rw [paired,field_join,← Real.exp_add,← Real.exp_add]
  simp only [join_left,join_right]
  congr 1
  ring

def Good (n : ℕ) (K : V → ℝ → ℝ) : Prop :=
  (∀ v, 0 ≤ K v 0) ∧
    ∀ k : ℕ, k+k ≤ n → ∀ v : V, PSD (fun i j : Fin k => K v (gap (left i) (right j)))

theorem form_psd {A : Fin k → Fin k → ℝ} (h : PSD A)
    (f : X → Fin k → ℝ) :
    PSD (fun x y => ∑ i, ∑ j, A i j * f x i * f y j) := by
  let p (x : X) : Vec (Fin k) := ∑ i, f x i • ket i
  have he (x y : X) : (∑ i, ∑ j, A i j * f x i * f y j) = br A (p x) (p y) := by
    unfold p
    rw [br_sum]
    simp only [br_smul,br_sum',br_smul',br_kk]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [he]
  refine ⟨fun x y => h.swap .., ?_⟩
  intro u
  have hp := h.nn (∑ x ∈ u.support, u x • p x)
  rw [br_sum] at hp
  simpa only [br_expand (v:=u) (w:=u),br_smul,br_sum',br_smul',mul_left_comm] using hp

theorem sum_psd {B : V → X → X → ℝ} (h : ∀ v, PSD (B v)) :
    PSD (fun x y => ∑ v, B v x y) := by
  have he (s : Finset V) : PSD (fun x y => ∑ v ∈ s, B v x y) := by
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using (PSD.zero (X:=X))
    | insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact (h i).add ih
  exact he _

theorem crossing_psd {K : V → ℝ → ℝ} (h : Good n K) (Q : V → X → ℝ) (k : ℕ) (hk : k+k ≤ n) :
    PSD (fun x y : Word X k => Real.exp (2*crossing K Q x y) - 1) := by
  have h₀ : PSD (fun x y : Word X k => crossing K Q x y) :=
    sum_psd (fun v => form_psd (h.2 k hk v) (fun x : Word X k => fun i => Q v (x i)))
  exact (h₀.scale (by norm_num : (0:ℝ) ≤ 2)).exp_sub_one

end Ohmic.Mirror
