module

public import Ohmic.MirrorLower
public import Ohmic.SlicePower

/-! Two independent signed steps. An idle pair of slots reports its occupation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} [Fintype V] {M k n : ℕ} (D E : Data V M)

abbrev Duo (V : Type) (M : ℕ) := State V M × State V M
abbrev Color (V : Type) (M : ℕ) := Option (Duo V M)

def herm (D : Data V M) :=
  (∀ e, D.t e.swap = D.t e) ∧ ∀ e, D.a e.swap = -D.a e

def stroke (n : ℕ) (a : Arc V) (m z : State V M) :=
  ((if a = none then (1:ℝ) else scale D n):ℂ) * piece D n a m z

theorem stroke_rev (hd : herm D) (n : ℕ) (a : Arc V) (m z : State V M) :
    star (stroke D n (reverseArc a) z m) = stroke D n a m z := by
  rw [stroke,stroke,star_mul,piece_rev D hd.1 hd.2,mul_comm]
  cases a <;> simp [reverseArc]

theorem stroke_off (n : ℕ) {m z : State V M} (h : m ≠ z) :
    stroke D n none m z = 0 := by
  have he : unpack z ≠ unpack m :=
    fun hh => h (by simpa using congrArg (pack M) hh.symm)
  simp [stroke,piece,change,he]

theorem stroke_diag (n : ℕ) (a : Arc V) (m : State V M) :
    stroke D n a m m =
      if a = none then (Real.exp (-(D.β * D.U m / n)):ℂ) else 0 := by
  cases a with
  | none => simp [stroke,piece,change,localWeight,is_valid,price,amplitude]
  | some e =>
    by_cases h : e.1 = e.2
    · simp [stroke,piece,localWeight,amplitude,h]
    have hx : unpack m ≠ unpack m + change (some e) := by
      intro hf
      simpa [change,jump,h,Ne.symm h] using congrFun hf e.1
    simp [stroke,piece,hx]

def paint (m : Duo V M) (a b : Arc V) : Color V M :=
  if a = none ∧ b = none then some m else none

def marker (n : ℕ) (c : Color V M) : Mat (Duo V M) :=
  Matrix.of fun m z => ∑ a, ∑ b, if paint m a b = c then
    stroke D n a m.1 z.1 * stroke E n b m.2 z.2 else 0

theorem marker_diag (n : ℕ) (c : Color V M) (m : Duo V M) :
    marker D E n c m m = if some m = c then
      (Real.exp (-(D.β * D.U m.1 / n)):ℂ) * Real.exp (-(E.β * E.U m.2 / n)) else 0 := by
  simp [marker,stroke_diag,Fintype.sum_option,paint]

theorem marker_nn (n : ℕ) (c : Color V M) (m : Duo V M) :
    0 ≤ (marker D E n c m m).re := by
  rw [marker_diag]
  split
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · simp

end Ohmic.Mirror
