module

public import Ohmic.UniformCube

/-! Independent event times are distinct almost surely, proved by counting pairs of equal tags. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory
open Set (Ico)

variable {k : ℕ} {i j : Fin k}

theorem tie_bound (h : i ≠ j) (n : ℕ) [NeZero n] :
    (cubeTime k {t | t i = t j}).toReal ≤ (n:ℝ)⁻¹ := by
  let U (a : Stamp 1 n) : Set (Fin k → ℝ) :=
    (({i,j} : Finset (Fin k)) : Set (Fin k)).pi fun _ => tag 1 n ⁻¹' {a}
  have hs : {t : Fin k → ℝ | t i = t j} ⊆ ⋃ a, U a := by
    intro t ht
    change t i = t j at ht
    refine Set.mem_iUnion.mpr ⟨tag 1 n (t i),?_⟩
    intro u hu
    simp only [SetLike.mem_coe,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [ht]
  have he (a) : cubeTime k (U a) = ENNReal.ofReal ((n:ℝ)⁻¹) ^ 2 := by
    unfold U cubeTime
    rw [Measure.pi_pi_finset]
    simp [h,tag_mass,sq]
  have hh := (measure_mono (μ:=cubeTime k) hs).trans (measure_iUnion_le _)
  simp only [he,tsum_fintype,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,one_mul,
    nsmul_eq_mul] at hh
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine (ENNReal.toReal_mono (by finiteness) hh).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem tie_zero (h : i ≠ j) : cubeTime k {t | t i = t j} = 0 := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have he : (cubeTime k {t | t i = t j}).toReal ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    exact tie_bound h n
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm he ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

def properTimes (t : Fin k → ℝ) := (∀ i, t i ∈ Ico (0:ℝ) 1) ∧ Function.Injective t

theorem times_ae (k : ℕ) : ∀ᵐ t ∂cubeTime k, properTimes t := by
  have ht (i : Fin k) : ∀ᵐ t ∂cubeTime k, t i ∈ Ico (0:ℝ) 1 :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin k => unitTime) (i:=i)).eventually unit_ae
  have hi (i j : Fin k) : ∀ᵐ t ∂cubeTime k, t i = t j → i = j := by
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    rw [ae_iff]
    simpa only [h,imp_false,not_not] using tie_zero h
  filter_upwards [ae_all_iff.mpr ht,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hi i))] with t h₁ h₂
  exact ⟨h₁,fun a b => h₂ a b⟩

end Clock.Dyson

end Phase
end Ohmic
