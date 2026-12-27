module

public import Ohmic.SliceCount
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! An auxiliary finite time step with unrestricted signed Hermitian bonds. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} {M k n : ℕ}

abbrev Arc (V : Type) := Option (V × V)
abbrev Tape (V : Type) (k : ℕ) := Fin k → Arc V

structure Data (V : Type) (M : ℕ) where
  β : ℝ
  U : State V M → ℝ
  t : V × V → ℝ
  a : V × V → ℤ
  θ : ℝ

def unpack (m : State V M) (j : V) : ℤ := (m j).val

def valid (M : ℕ) (q : V → ℤ) := ∀ j, q j ∈ Set.Icc (0:ℤ) M

def pack (M : ℕ) (q : V → ℤ) : State V M := fun j =>
  ⟨min (q j).toNat M,Nat.lt_succ_of_le (min_le_right ..)⟩

theorem is_valid (m : State V M) : valid M (unpack m) :=
  fun j => ⟨Int.natCast_nonneg _,by unfold unpack; exact_mod_cast Nat.le_of_lt_succ (m j).isLt⟩

theorem unpack_pack {q : V → ℤ} (h : valid M q) : unpack (pack M q) = q := by
  funext j
  have hj := h j
  simp only [Set.mem_Icc] at hj
  simp only [unpack,pack]
  omega

@[simp] theorem pack_unpack (m : State V M) : pack M (unpack m) = m := by
  funext j
  apply Fin.ext
  simpa [unpack,pack] using Nat.le_of_lt_succ (m j).isLt

def change (b : Arc V) : V → ℤ := b.elim 0 jump

def stock (m : State V M) (y : Tape V k) (i : ℕ) :=
  unpack m + ∑ j, if j.val < i then change (y j) else 0

def reverseArc (b : Arc V) : Arc V := b.map Prod.swap

theorem back (b : Arc V) : change (reverseArc b) = -change b := by
  cases b with
  | none => simp [change,reverseArc]
  | some e =>
    funext j
    simp [change,reverseArc,jump]

def tip (m : State V M) (e : V × V) :=
  Real.sqrt ((m e.1).val * ((m e.2).val + 1 : ℝ))

variable [Fintype V] (D : Data V M)

def price (D : Data V M) (q : V → ℤ) (b : Arc V) :=
  if b = none then D.U (pack M q) else 0

def amplitude (q : V → ℤ) (b : Arc V) : ℂ :=
  match b with
  | none => 1
  | some e => if e.1 = e.2 then 0 else
    ((D.β * D.t e * tip (pack M q) e / rate M D.β D.t : ℝ):ℂ) *
      Complex.exp ((D.θ * D.a e : ℝ) * Complex.I)

def localWeight (n : ℕ) (q : V → ℤ) (b : Arc V) : ℂ :=
  if valid M q then (Real.exp (-(D.β * price D q b / n)) : ℂ) * amplitude D q b else 0

def entryWeight (n : ℕ) (m z : State V M) (y : Tape V k) : ℂ :=
  if unpack z = stock m y k then
    ∏ i, localWeight D n (stock m y i.val) (y i) else 0

def piece (n : ℕ) (b : Arc V) : Matrix (State V M) (State V M) ℂ :=
  Matrix.of fun m z => if unpack z = unpack m + change b then localWeight D n (unpack m) b else 0

def scale (n : ℕ) : ℝ := rate M D.β D.t / n

def step (n : ℕ) : Matrix (State V M) (State V M) ℂ :=
  ∑ b : Arc V, ((if b = none then (1:ℝ) else scale D n):ℂ) • piece D n b

omit [Fintype V] in
theorem tip_swap {m z : State V M} {e : V × V} (hne : e.1 ≠ e.2)
    (h : unpack z = unpack m + jump e) : tip z e.swap = tip m e := by
  have h1 := congrFun h e.1
  have h2 := congrFun h e.2
  simp [unpack,jump,hne,hne.symm] at h1 h2
  have he : ((z e.1).val:ℝ) + 1 = (m e.1).val := by
    exact_mod_cast (show (z e.1).val+1 = (m e.1).val by omega)
  have hf : ((z e.2).val:ℝ) = (m e.2).val + 1 := by exact_mod_cast h2
  rw [tip,tip,Prod.fst_swap,Prod.snd_swap,he,hf,mul_comm]

end Ohmic.Slice
