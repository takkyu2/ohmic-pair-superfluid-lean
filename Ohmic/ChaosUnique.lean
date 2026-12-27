module

public import Ohmic.ChaosMixed
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Rectangle uniqueness and removal of the frequency cutoff. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {n : ℕ} {g : Room b}

def marker (s : Set Ω) := s.indicator fun _ => (1:ℝ)

theorem marker_bm {s : Set Ω} (hs : MeasurableSet s) : BM (marker s) := by
  refine ⟨measurable_const.indicator hs,1,zero_le_one,fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [marker,hx]

omit [MeasurableSpace Ω] in
theorem rectangle (s : Fin n → Set Ω) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    (Set.pi Set.univ s).indicator f x = f x * ∏ i, marker (s i) (x i) := by
  by_cases hx : x ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem hx,prod_eq_one (fun i _ => Set.indicator_of_mem (hx i (Set.mem_univ i)) _),mul_one]
  rw [Set.indicator_of_notMem hx]
  rw [Set.mem_univ_pi] at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  rw [prod_eq_zero (mem_univ i) (show marker (s i) (x i) = 0 from Set.indicator_of_notMem hi _),mul_zero]

theorem Silent.box (hg : Silent g) (hf : Fixed g) (K : ℕ) (s : Fin n → Set Ω)
    (hs : ∀ i, MeasurableSet (s i)) :
    (∫ x in Set.pi Set.univ s, slice g n K x ∂space b n) = 0 := by
  rw [← integral_indicator (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  simp only [rectangle]
  exact hg.rectangles hf K (fun i => marker_bm (hs i))

open MeasurableSpace in
theorem Silent.slice_ae (hg : Silent g) (hf : Fixed g) (n K : ℕ) :
    slice g n K =ᵐ[space b n] 0 := by
  have ht := slice_int g n K
  have hw : (∫ x, slice g n K x ∂space b n) = 0 := by
    simpa using hg.slice_zero n K (BM.const 1)
  apply ht.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  refine MeasurableSpace.induction_on_inter generateFrom_pi.symm
    (IsPiSystem.pi (fun _ => isPiSystem_measurableSet)) (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨u,hu,rfl⟩
    exact hg.box hf K u (Set.mem_univ_pi.mp hu)
  · intro t htm ih
    rw [setIntegral_compl htm ht,ih,hw,sub_zero]
  · intro f hd hm ih
    rw [integral_iUnion hm hd ht.integrableOn]
    simp [ih]

theorem Silent.each (hg : Silent g) (hf : Fixed g) (n : ℕ) :
    ∀ᵐ x ∂space b n, g (append n x) = 0 := by
  filter_upwards [ae_all_iff.mpr (hg.slice_ae hf n)] with x hx
  obtain ⟨K,hK⟩ := (eventually_all.mpr (fun i => exhaust b (x i))).exists
  have he (i : Fin n) : flag b K (x i) = 1 := Set.indicator_of_mem (hK i) (fun _ => (1:ℝ))
  have hp := (Real.sqrt_pos.mpr (weight_pos b n x)).ne'
  simpa [slice,residual,he,hp] using hx K

theorem Silent.null (hg : Silent g) (hf : Fixed g) : g = 0 := by
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero ..).symm
  exact almost (hg.each hf) (measurableSet_eq_fun (Lp.stronglyMeasurable g).measurable measurable_const)

end Ohmic.Fock.Chaos
