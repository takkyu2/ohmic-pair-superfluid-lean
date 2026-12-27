module

public import Ohmic.ChaosProduct
public import Ohmic.ChaosPolar

/-! Polarizing the diagonal integral tests in all number sectors, including the vacuum. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {n : ℕ} {g : Room b} {F : Fin n → Ω → ℝ}

theorem mix_bm (h : ∀ i, BM (F i)) (s : Fin n → Bool) : BM (mix s F) :=
  BM.sum _ fun i _ => (BM.const _).mul (h i)

theorem Silent.mixed (hg : Silent g) (K : ℕ) (h : ∀ i, BM (F i)) :
    (∫ x, ∑ s : Fin n → Bool, sign s * (slice g n K x * ∏ i, mix s F (x i))
        ∂space b n) = 0 := by
  rw [integral_finsetSum _ fun s _ => (slice_prod_int g K (F:=fun _ : Fin n => mix s F)
    (fun _ => mix_bm h s)).const_mul _]
  refine sum_eq_zero fun s _ => ?_
  rw [integral_const_mul,hg.slice_zero n K (mix_bm h s), mul_zero]

def onto (n : ℕ) : Finset (Fin n → Fin n) := univ.filter Function.Surjective

omit [MeasurableSpace Ω] in
theorem collect (F : Fin n → Ω → ℝ) (x : Fin n → Ω) (r : ℝ) :
    (∑ s : Fin n → Bool, sign s * (r * ∏ i, mix s F (x i))) =
    ∑ e ∈ onto n, r * ∏ i, F (e i) (x i) := by
  simp only [mul_left_comm (sign _) r, ← mul_sum,onto,sum_filter]
  exact congrArg (r * ·) (polar F x)

theorem Silent.rectangles (hg : Silent g) (hf : Fixed g) (K : ℕ) (h : ∀ i, BM (F i)) :
    (∫ x, slice g n K x * ∏ i, F i (x i) ∂space b n) = 0 := by
  have ht := hg.mixed K h
  simp only [collect] at ht
  rw [integral_finsetSum _ (fun e _ => slice_prod_int g K
    (F:=fun i => F (e i)) (fun i => h (e i)))] at ht
  have ht' := sum_congr (rfl : onto n = onto n) (fun e he =>
    hf.same K F (mem_filter.mp he).2)
  rw [ht',sum_const,nsmul_eq_mul] at ht
  have hp : 0 < (onto n).card := card_pos.mpr ⟨id,mem_filter.mpr ⟨mem_univ _,Function.surjective_id⟩⟩
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

end Ohmic.Fock.Chaos
