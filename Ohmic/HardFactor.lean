module

public import Ohmic.HardLocal

/-! The one-hop and two-hop kernels decompose on each pair of canonical sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {S : Set V}

section
variable [DecidablePred (· ∈ S)] {x y z : Basis V n} {m : Bool → ℕ} {a b c : Basis S m}

omit [DecidablePred (· ∈ S)] in
def rest (S : Set V) (x y : Basis V n) : ℝ := if read Sᶜ x.val = read Sᶜ y.val then 1 else 0

theorem point_in (hb : read S y.val = b.val)
    (hc : read S z.val = c.val) (he : read Sᶜ z.val = read Sᶜ x.val) :
    point y z = point b c * rest S x y := by
  have hh : y = z ↔ b = c ∧ read Sᶜ x.val = read Sᶜ y.val := by
    rw [← Subtype.val_inj,read_inj S,hb,hc,he]
    rw [Subtype.val_inj,eq_comm (a:=read Sᶜ x.val)]
  simp only [point,hh,rest,ite_and]
  split <;> simp

theorem single_in (ha : read S x.val = a.val) (hb : read S y.val = b.val)
    (s : Bool) (i j : S) :
    single J x y s i.val j.val = single (sub S J) a b s i j * rest S x y := by
  have hc := change_in s ha i j
  have he := change_out (x:=x) s (show i.val ∉ Sᶜ from not_not.mpr i.property)
    (show j.val ∉ Sᶜ from not_not.mpr j.property)
  have e {X : Type} (u v : X) : point u v = point v u := by simp [point,eq_comm]
  rw [single,single,e (change x ..),point_in hb hc he,e b,factor_in s ha,mul_assoc]

theorem two_in (ha : read S x.val = a.val) (hb : read S y.val = b.val)
    (s : Bool) (i j : S) :
    two J x y s i.val j.val = two (sub S J) a b s i j * rest S x y := by
  have hc := both_in ha i j
  have he := both_out (x:=x) (show i.val ∉ Sᶜ from not_not.mpr i.property)
    (show j.val ∉ Sᶜ from not_not.mpr j.property)
  simp only [two,second,factor_in s ha,point_in hb ha rfl,point_in hb hc he,
    live_in (!s) ha,add_mul,ite_mul,zero_mul,mul_assoc]

end

theorem cut_sum (hs : SplitAt S J) (f : V → V → ℝ) (h : ∀ i j, J i j = 0 → f i j = 0) :
    (∑ i, ∑ j, f i j) = (∑ i : S, ∑ j : S, f i.val j.val) +
      (∑ i : (Sᶜ : Set V), ∑ j : (Sᶜ : Set V), f i.val j.val) := by
  rw [sum_cut S]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_cut S,add_eq_left]
    refine Finset.sum_eq_zero fun j _ => h _ _ ?_
    by_contra he; exact j.property ((hs _ _ he).mp i.property)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_cut S,add_eq_right]
  refine Finset.sum_eq_zero fun j _ => h _ _ ?_
  by_contra he; exact i.property ((hs _ _ he).mpr j.property)

variable {k : Counts}

theorem left_rest (x y : Fiber S n k) : rest S x.val y.val = point (right S x) (right S y) := by
  have he : read Sᶜ x.val.val = read Sᶜ y.val.val ↔ right S x = right S y := Subtype.val_inj (a:=right S x) (b:=right S y)
  simp only [rest,point,he]
  congr!

theorem right_rest (x y : Fiber S n k) : rest Sᶜ x.val y.val = point (left S x) (left S y) := by
  have he : read Sᶜᶜ x.val.val = read Sᶜᶜ y.val.val ↔ left S x = left S y := by
    rw [compl_compl]; exact Subtype.val_inj (a:=left S x) (b:=left S y)
  simp only [rest,point,he]
  congr!

theorem hopping_cut (hs : SplitAt S J) (x y : Fiber S n k) :
    hopping J x.val y.val =
      hopping (sub S J) (left S x) (left S y) * point (right S x) (right S y) +
      point (left S x) (left S y) * hopping (sub Sᶜ J) (right S x) (right S y) := by
  have h₁ : read S x.val.val = (left S x).val := rfl
  have h₂ : read Sᶜ x.val.val = (right S x).val := rfl
  have h₃ : read S y.val.val = (left S y).val := rfl
  have h₄ : read Sᶜ y.val.val = (right S y).val := rfl
  unfold hopping
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cut_sum hs _ (by intro i j he; simp [single,factor,he])]
  simp only [single_in h₁ h₃,single_in (S:=Sᶜ) h₂ h₄,left_rest,right_rest,
    Finset.sum_mul,mul_comm (point (left S x) (left S y))]

theorem pairKernel_cut (hs : SplitAt S J) (x y : Fiber S n k) :
    pairKernel J x.val y.val =
      pairKernel (sub S J) (left S x) (left S y) * point (right S x) (right S y) +
      point (left S x) (left S y) * pairKernel (sub Sᶜ J) (right S x) (right S y) := by
  have h₁ : read S x.val.val = (left S x).val := rfl
  have h₂ : read Sᶜ x.val.val = (right S x).val := rfl
  have h₃ : read S y.val.val = (left S y).val := rfl
  have h₄ : read Sᶜ y.val.val = (right S y).val := rfl
  unfold pairKernel
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cut_sum hs _ (by intro i j he; simp [two,factor,he])]
  simp only [two_in h₁ h₃,two_in (S:=Sᶜ) h₂ h₄,left_rest,right_rest,
    Finset.sum_mul,mul_comm (point (left S x) (left S y))]

end Ohmic.Fock.Hard
