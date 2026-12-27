module

public import Ohmic.SliceMatrix

/-! An extra slot changes just the terminal occupation and the slot count. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} {M k n : ℕ}

def append (y : Tape V k) (b : Arc V) : Tape V (k+1) :=
  Fin.snoc (α:=fun _ => Arc V) y b

@[simp] theorem append_cast (y : Tape V k) (b : Arc V) (i : Fin k) :
    append y b i.castSucc = y i := by simp [append]

@[simp] theorem append_last (y : Tape V k) (b : Arc V) :
    append y b (Fin.last k) = b := by simp [append]

theorem stock_old (m : State V M) (y : Tape V k) (b : Arc V) {i : ℕ} (hi : i ≤ k) :
    stock m (append y b) i = stock m y i := by
  rw [stock,Fin.sum_univ_castSucc]
  simp [stock,not_lt.mpr hi]

theorem stock_end (m : State V M) (y : Tape V k) (b : Arc V) :
    stock m (append y b) (k+1) = stock m y k + change b := by
  rw [stock,Fin.sum_univ_castSucc]
  simp [stock,add_assoc]

theorem slots_append (y : Tape V k) (b : Arc V) :
    (slots (append y b)).card = (slots y).card + if b = none then 0 else 1 := by
  have e {u : ℕ} (x : Tape V u) : (slots x).card = ∑ i, if x i ≠ none then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [e,Fin.sum_univ_castSucc,e]
  simp [ite_not]

variable [Fintype V] (D : Data V M)

theorem concat (m z : State V M) (y : Tape V k) (b : Arc V) :
    ∑ v, entryWeight D n m v y * piece D n b v z =
      entryWeight D n m z (append y b) := by
  have e : entryWeight D n m z (append y b) =
      if unpack z = stock m y k + change b then
        (∏ i, localWeight D n (stock m y i.val) (y i)) * localWeight D n (stock m y k) b else 0 := by
    rw [entryWeight,stock_end,Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,append_cast,Fin.val_last,append_last,stock_old _ _ _ le_rfl]
    split
    · congr 1
      exact prod_congr rfl fun i _ => by rw [stock_old _ _ _ i.isLt.le]
    rfl
  rw [e]
  by_cases h : valid M (stock m y k)
  · rw [sum_eq_single (pack M (stock m y k))]
    · simp only [entryWeight,piece,Matrix.of_apply,unpack_pack h,ite_true]
      split <;> simp
    · intro v _ hv
      have he : unpack v ≠ stock m y k := by
        intro he
        exact hv (by rw [← he,pack_unpack])
      simp [entryWeight,he]
    · simp
  have hx (v : State V M) : unpack v ≠ stock m y k := by
    intro hv
    exact h (hv ▸ is_valid v)
  simp [entryWeight,hx,localWeight,h]

end Ohmic.Slice
