module

public import Ohmic.SliceCount
public import Ohmic.TagsOrder

/-! Independent times and exact sums on the single-species clock. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} {M k n : ℕ}

open Phase Phase.Clock
open Phase.Clock.Dyson (tag tag_meas tag_integral tags tags_meas tags_integral cubeTime)

def stamp (n : ℕ) [NeZero n] : Stamp 1 n ≃ Fin n where
  toFun := Prod.snd
  invFun j := (0,j)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

def bin (n : ℕ) [NeZero n] (s : ℝ) := stamp n (tag 1 n s)
def bins (n : ℕ) [NeZero n] (s : Fin k → ℝ) (i : Fin k) := bin n (s i)

variable [NeZero n]

theorem bin_eq (s : ℝ) : (bin n s).val = rank (tag 1 n s) := by
  simp [bin,stamp,rank,Fin.eq_zero]

theorem bin_meas : Measurable (bin n) := measurable_snd.comp (tag_meas 1 n)
theorem bins_meas : Measurable (bins n (k:=k)) :=
  Measurable.of_eval fun i => bin_meas.comp (measurable_pi_apply i)

theorem bin_integral (f : Fin n → ℝ) :
    ∫ s, f (bin n s) ∂unitTime = (n:ℝ)⁻¹ * ∑ i, f i := by
  have h := tag_integral (B:=1) (n:=n) (f ∘ stamp n)
  simpa only [mean,Function.comp_apply,Fintype.card_prod,Fintype.card_fin,one_mul,
    Equiv.sum_comp,bin] using h

theorem bins_integral (f : (Fin k → Fin n) → ℝ) :
    ∫ s, f (bins n s) ∂cubeTime k = ((n:ℝ)^k)⁻¹ * ∑ y, f y := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin k)) (stamp n)
  have h := tags_integral (B:=1) (n:=n) (f ∘ e)
  rw [mean] at h
  simp only [Function.comp_apply,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    one_mul,Equiv.sum_comp,Nat.cast_pow] at h
  exact h

variable {E : Type} [Fintype E]

def sampling (F : (Fin n → Option E) → ℝ) (l : Fin k → E) (s : Fin k → ℝ) :=
  sampled F (zip k (l,bins n s))

omit [Fintype E] in
theorem sample_meas (F : (Fin n → Option E) → ℝ) (l : Fin k → E) :
    Measurable (sampling F l) :=
  (measurable_of_countable (fun y => sampled F (zip k (l,y)))).comp bins_meas

theorem allocation (r : ℝ) (F : (Fin n → Option E) → ℝ) :
    HasSum (fun k : ℕ => r^k / k.factorial *
        ∑ l : Fin k → E, ∫ s, sampling F l s ∂cubeTime k)
      (∑ x, (r/n)^((slots x).card) * F x) := by
  refine (series (r/n) F).congr_fun fun k => ?_
  rw [← Equiv.sum_comp (zip (I:=Fin n) (E:=E) k) (sampled F),Fintype.sum_prod_type]
  have he (l : Fin k → E) :
      (∫ s, sampling F l s ∂cubeTime k) =
        ((n:ℝ)^k)⁻¹ * ∑ y, sampled F (zip k (l,y)) :=
    bins_integral (fun y => sampled F (zip k (l,y)))
  simp only [he,← mul_sum,div_eq_mul_inv]
  ring

end Ohmic.Slice
