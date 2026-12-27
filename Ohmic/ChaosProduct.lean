module

public import Ohmic.ChaosBand
public import Ohmic.ChaosFixed

/-! Integrating a product test against a symmetric section. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {n : ℕ} {g : Room b} {F : Fin n → Ω → ℝ}

theorem slice_prod_int (g : Room b) (K : ℕ) (h : ∀ i, BM (F i)) :
    Integrable (fun x => slice g n K x * ∏ i, F i (x i)) (space b n) := by
  have hm : BM (fun x : Fin n → Ω => ∏ i, F i (x i)) :=
    BM.prod _ (fun i _ => (h i).comp (measurable_pi_apply i))
  obtain ⟨C,_,hC⟩ := hm.bound
  have ht := slice_int g n K
  exact (ht.norm.mul_const C).mono' (ht.aestronglyMeasurable.mul hm.meas.aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_mul,Real.norm_eq_abs (∏ i, F i (x i))]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

theorem Fixed.slice_ae (hg : Fixed g) (K : ℕ) (e : Equiv.Perm (Fin n)) :
    ∀ᵐ x ∂space b n, slice g n K (reindex Ω e x) = slice g n K x := by
  filter_upwards [hg.reorder e] with x hx
  rw [slice,slice,hx,Chaos.reorder]
  exact congrArg (_ * ·) (Equiv.prod_comp e fun i => flag b K (x i))

theorem Fixed.same (hg : Fixed g) (K : ℕ) (F : Fin n → Ω → ℝ) {e : Fin n → Fin n}
    (he : Function.Surjective e) :
    (∫ x, slice g n K x * ∏ i, F (e i) (x i) ∂space b n) =
      ∫ x, slice g n K x * ∏ i, F i (x i) ∂space b n := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective e (Finite.surjective_iff_bijective.mp he)
  rw [← (mp b σ).integral_comp' (fun x => slice g n K x * ∏ i, F (e i) (x i))]
  apply integral_congr_ae
  filter_upwards [hg.slice_ae K σ] with x hx
  rw [hx,Chaos.reorder]
  exact congrArg (_ * ·) (Equiv.prod_comp σ fun i => F i (x i))

end Ohmic.Fock.Chaos
