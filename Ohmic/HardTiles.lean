module

public import Ohmic.HardCover
public import Ohmic.Square

/-! Translated square partitions, including the final incomplete row and column. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {L m : ℕ} [NeZero L]

def axis (m : ℕ) (x : ZMod L) := x.val/m

def intact (L : ℕ) [NeZero L] (m : ℕ) : ℝ :=
  ∑ x : ZMod L, if axis m x = axis m (x+1) then 1 else 0

theorem broken_lt (h : 1 < L) {x y : ZMod L}
    (hx : axis m x ≠ axis m (x+1)) (hy : x.val < y.val) : axis m x < axis m y := by
  let : Fact (1 < L) := ⟨h⟩
  have hv := y.val_lt
  have he : (x+1).val = x.val+1 := by
    rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega),ZMod.val_one]
  unfold axis at *
  rw [he] at hx
  exact lt_of_lt_of_le ((Nat.div_le_div_right (Nat.le_succ _)).lt_of_ne hx)
    (Nat.div_le_div_right hy)

theorem intact_bounds (hL : 1 < L) (hl : m ≤ L) :
    intact L m ≤ L ∧ (m:ℝ)*(L - intact L m) ≤ 2*L := by
  let lost := Finset.univ.filter (fun x : ZMod L => axis m x ≠ axis m (x+1))
  have hb : lost.card ≤ L/m+1 := by
    rw [← Finset.card_range (L/m+1)]
    apply Finset.card_le_card_of_injOn (axis m)
    · exact fun x _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (x.val_lt.le)))
    intro x hx y hy he
    apply ZMod.val_injective
    rcases lt_trichotomy x.val y.val with h|h|h
    · exact False.elim ((broken_lt hL (Finset.mem_filter.mp hx).2 h).ne he)
    · exact h
    exact False.elim ((broken_lt hL (Finset.mem_filter.mp hy).2 h).ne he.symm)
  have hd : m*lost.card ≤ 2*L := by
    apply (Nat.mul_le_mul_left m hb).trans
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le L m
    omega
  have he : intact L m + lost.card = (L:ℝ) := by
    simp only [intact,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s:=Finset.univ) (fun x : ZMod L => axis m x = axis m (x+1))).trans
      ((Finset.card_univ.trans (ZMod.card L)))
  constructor
  · linarith only [he,Nat.cast_nonneg (α:=ℝ) lost.card]
  rw [show (L:ℝ)-intact L m = lost.card by linarith only [he]]
  exact_mod_cast hd

theorem intact_ratio (hm : 4 ≤ m) (hl : m ≤ L) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ (m:ℝ)*(r-1) ≤ 4 ∧ r*intact L m = L := by
  obtain ⟨hu,hd⟩ := intact_bounds (by omega : 1 < L) hl
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hl' : (m:ℝ) ≤ L := by exact_mod_cast hl
  have he : (L:ℝ) ≤ 2 * intact L m := by nlinarith
  have h : 0 < intact L m := by linarith
  refine ⟨L/intact L m,(one_le_div h).mpr hu,(div_le_iff₀ h).mpr he,?_,div_mul_cancel₀ _ h.ne'⟩
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ h.ne',one_mul]
  linarith

def cell (m : ℕ) (x : Square L) := (axis m x.1,axis m x.2)

def translate (m : ℕ) (a x : Square L) := cell m (a+x)

def localSite (hm : 0 < m) (x : ZMod L) : Fin m := ⟨x.val % m,Nat.mod_lt _ hm⟩

theorem recover_site (hm : 0 < m) {x y : ZMod L} (h : axis m x = axis m y)
    (hh : localSite hm x = localSite hm y) : x=y := by
  have he : x.val % m = y.val % m := congrArg Fin.val hh
  apply ZMod.val_injective
  unfold axis at h
  have ht := Nat.div_add_mod x.val m
  rw [he,h,Nat.div_add_mod] at ht
  exact ht.symm

theorem cells_translated (hm : 0 < m) (a : Square L) :
    Cells (keep (translate m a) (square L)) (m^2) := by
  refine ⟨ℕ × ℕ,Fin m × Fin m,inferInstance,translate m a,
    fun x => (localSite hm (a+x).1,localSite hm (a+x).2),by simp [sq],
    fun _ _ h => keep_label h,?_⟩
  intro i j he hs
  apply add_left_cancel (a:=a)
  exact Prod.ext (recover_site hm (congrArg Prod.fst he) (congrArg Prod.fst hs))
    (recover_site hm (congrArg Prod.snd he) (congrArg Prod.snd hs))

end Ohmic.Fock.Hard
