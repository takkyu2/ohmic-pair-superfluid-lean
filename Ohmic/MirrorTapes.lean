module

public import Ohmic.MirrorHermitian

/-! Exact reconstruction of a pair of marked tapes by one transfer matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} [Fintype V] {M k n : ℕ} (D E : Data V M)

def paid (n : ℕ) (m z : State V M) (x : Tape V k) : ℂ :=
  ↑(scale D n ^ (slots x).card) * entryWeight D n m z x

theorem paid_zero (n : ℕ) (m z : State V M) (x : Tape V 0) :
    paid D n m z x = if m = z then 1 else 0 := by
  have he : unpack z = unpack m ↔ m = z :=
    ⟨fun h => by simpa using congrArg (pack M) h.symm,by rintro rfl; rfl⟩
  simp [paid,entryWeight,stock,he,slots]

theorem paid_append (n : ℕ) (m z : State V M) (x : Tape V k) (a : Arc V) :
    paid D n m z (append x a) = ∑ p, paid D n m p x * stroke D n a p z := by
  rw [paid,← concat,slots_append,pow_add,Complex.ofReal_mul,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  cases a <;> simp only [paid,stroke,ite_true,reduceCtorEq,ite_false,pow_zero,pow_one,
    Complex.ofReal_one] <;> ring

def both (n : ℕ) (m z : Duo V M) (x y : Tape V k) : ℂ :=
  paid D n m.1 z.1 x * paid E n m.2 z.2 y

theorem both_append (n : ℕ) (m z : Duo V M) (x y : Tape V k) (a b : Arc V) :
    both D E n m z (append x a) (append y b) =
      ∑ p : Duo V M, both D E n m p x y *
        (stroke D n a p.1 z.1 * stroke E n b p.2 z.2) := by
  simp only [both,paid_append,sum_mul,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

def record (m : Duo V M) (x y : Tape V k) : Word (Color V M) k :=
  fun i => paint (pack M (stock m.1 x i.val),pack M (stock m.2 y i.val)) (x i) (y i)

theorem paid_end (n : ℕ) (m p : State V M) (x : Tape V k)
    (h : paid D n m p x ≠ 0) : pack M (stock m x k) = p := by
  by_cases he : unpack p = stock m x k
  · rw [← he,pack_unpack]
  simp [paid,entryWeight,he] at h

theorem record_append (n : ℕ) (m p : Duo V M) (x y : Tape V k) (a b : Arc V)
    (h : both D E n m p x y ≠ 0) :
    record m (append x a) (append y b) = Fin.snoc (record m x y) (paint p a b) := by
  have h₁ := paid_end D n m.1 p.1 x (left_ne_zero_of_mul h)
  have h₂ := paid_end E n m.2 p.2 y (right_ne_zero_of_mul h)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [record,stock_old _ _ _ le_rfl,h₁,h₂]
  · simp [record,stock_old _ _ _ j.isLt.le]

end Ohmic.Mirror
