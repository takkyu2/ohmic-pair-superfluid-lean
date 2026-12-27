module

public import Ohmic.Integer

/-! Splitting the full coherent form into complementary spatial regions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock

open Classical

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℝ}

namespace Split

variable (S : Set V)

abbrev part (S : Set V) (f : Label V p) : Label S p where
  val i := f (i.1.val,i.2)
  bm := f.bm.comp (by fun_prop)
  reg := f.reg.comp (a := fun i : S × ℝ => (i.1.val,i.2)) (by fun_prop)

def restrict (S : Set V) (r : V → ℝ) (i : S) := r i

theorem integral_parts (hp : 0 ≤ p) {f : V × ℝ → ℝ} (hf : BM f) :
    ∫ i, f i ∂(medium V p).μ =
      (∫ i : S × ℝ, f (i.1.val,i.2) ∂(medium S p).μ) +
      (∫ i : (Sᶜ : Set V) × ℝ, f (i.1.val,i.2) ∂(medium (Sᶜ : Set V) p).μ) := by
  rw [medium_integral hp hf, medium_integral hp (hf.comp (by fun_prop)),
    medium_integral hp (hf.comp (by fun_prop)),← mul_add]
  congr 1
  rw [← (Equiv.Set.sumCompl S).sum_comp,Fintype.sum_sum_type]
  rfl

theorem split_inner (hp : 0 ≤ p) (f g : Label V p) :
    innerK f g = innerK (part S f) (part S g) * innerK (part Sᶜ f) (part Sᶜ g) := by
  rw [inner_action,inner_action,inner_action,
    integral_parts S hp (actionBM f g), neg_add, Real.exp_add]
  rfl

theorem split_energy (hp : 0 ≤ p) (r : V → ℝ) (f g : Label V p) :
    energyK (charge r) f g =
      energyK (charge (restrict S r)) (part S f) (part S g) *
        innerK (part Sᶜ f) (part Sᶜ g) +
      innerK (part S f) (part S g) *
        energyK (charge (restrict Sᶜ r)) (part Sᶜ f) (part Sᶜ g) := by
  rw [energyK,integral_parts S hp ((shiftedBM _ f).mul (shiftedBM _ g)),
    split_inner S hp]
  rw [energyK,energyK,add_mul,← mul_assoc,mul_left_comm _ (innerK (part S f) (part S g))]
  rfl

theorem bm_slices {f : V × ℝ → ℝ}
    (h : ∀ i, BM (fun t => f (i,t))) : BM f := by
  have hh := BM.sum (Finset.univ : Finset V) (u := fun i (x : V × ℝ) =>
      if i = x.1 then f (i,x.2) else 0) fun j _ =>
    BM.ite (measurableSet_eq_fun measurable_const measurable_fst)
      ((h j).comp measurable_snd) (BM.const 0)
  simpa using hh

def sew (f : Label S p) (g : Label (Sᶜ : Set V) p) : Label V p where
  val i := if h : i.1 ∈ S then f (⟨i.1,h⟩,i.2) else g (⟨i.1,h⟩,i.2)
  bm := by
    apply bm_slices
    intro i
    by_cases h : i ∈ S
    · simpa [h] using f.bm.comp (a := fun t => (⟨i,h⟩,t)) measurable_prodMk_left
    · simpa [h] using g.bm.comp (a := fun t => (⟨i,h⟩,t)) measurable_prodMk_left
  reg := by
    apply bm_slices
    intro i
    by_cases h : i ∈ S
    · simpa [h,medium] using f.reg.comp (a := fun t => (⟨i,h⟩,t)) measurable_prodMk_left
    · simpa [h,medium] using g.reg.comp (a := fun t => (⟨i,h⟩,t)) measurable_prodMk_left

@[simp] theorem part_sew (f : Label S p) (g : Label (Sᶜ : Set V) p) :
    part S (sew S f g) = f := by
  ext ⟨i,x⟩
  simp [sew,i.property]

@[simp] theorem other_sew (f : Label S p) (g : Label (Sᶜ : Set V) p) :
    part Sᶜ (sew S f g) = g := by
  ext ⟨i,x⟩
  simp [sew,show i.val ∉ S from i.property]

end Split
end Ohmic.Fock
