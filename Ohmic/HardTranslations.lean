module

public import Ohmic.HardTiles

/-! Counting the number of partitions that retain a given oriented nearest-neighbour edge. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {L m : ℕ} [NeZero L]

def amount (m : ℕ) (d : Square L) : ℝ :=
  ∑ a : Square L, if cell m a = cell m (a+d) then 1 else 0

theorem amount_neg (m : ℕ) (d : Square L) : amount m (-d) = amount m d := by
  unfold amount
  rw [← Equiv.sum_comp (Equiv.addRight d)
    (fun a => if cell m a = cell m (a + -d) then (1:ℝ) else 0)]
  simp only [Equiv.coe_addRight,add_neg_cancel_right,eq_comm (a:=cell m (_+d))]

theorem amount_steps (m : ℕ) {d : Square L} (hd : d ∈ steps L) :
    amount m d = (L:ℝ) * intact L m := by
  have h₁ : amount m ((1,0) : Square L) = (L:ℝ)*intact L m := by
    rw [amount,Fintype.sum_prod_type_right]
    simp [cell,ZMod.card,intact]
  have h₂ : amount m ((0,1) : Square L) = (L:ℝ)*intact L m := by
    rw [amount,Fintype.sum_prod_type]
    simp [cell,ZMod.card,intact]
  simp only [steps,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact h₁
  · simpa using (amount_neg m ((1,0):Square L)).trans h₁
  · exact h₂
  · simpa using (amount_neg m ((0,1):Square L)).trans h₂

theorem translated_cover {r : ℝ} (hr : r*intact L m = L) :
    Covers (square L) (translate m) r := by
  intro i j
  by_cases h : j - i ∈ steps L
  · have he : (∑ a : Square L, keep (translate m a) (square L) i j) =
        amount m (j-i) := by
      unfold amount
      rw [← Equiv.sum_comp (Equiv.addRight i)
        (fun a => if cell m a = cell m (a + (j-i)) then (1:ℝ) else 0)]
      have hi (a : Square L) : a+i+(j-i)=a+j := by abel
      simp [keep,square,h,translate,hi]
    unfold Mean
    rw [he,amount_steps m h,mul_left_comm,hr]
    simp [square,h,Square,ZMod.card]
  simp [Mean,keep,square,h]

end Ohmic.Fock.Hard
