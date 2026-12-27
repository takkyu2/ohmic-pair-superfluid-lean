module

public import Ohmic.Resample

/-! A two-incidence Cauchy inequality for a single random input. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Tensor

variable {V Ω : Type} [DecidableEq V] [Fintype Ω] [Nonempty Ω]

def rms (f : Ω → ℝ) := Real.sqrt (mean (fun x => f x ^ 2))

omit [Nonempty Ω] in
theorem rms_nn (f : Ω → ℝ) : 0 ≤ rms f := Real.sqrt_nonneg _

theorem rms_sq (f : Ω → ℝ) : rms f ^ 2 = mean (fun x => f x ^ 2) :=
  Real.sq_sqrt (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))

theorem cs (f g : Ω → ℝ) : mean (fun x => f x * g x) ≤ rms f * rms g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nn _) (rms_nn _))
  rw [mul_pow,rms_sq,rms_sq,mean,mean,mean,mul_pow,mul_mul_mul_comm,← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem simple (s : Finset V) (hs : s.card ≤ 2) (f : V → Ω → ℝ) :
    mean (fun x => ∏ i ∈ s, f i x) ≤ ∏ i ∈ s, rms (f i) := by
  rcases eq_empty_or_nonempty s with rfl | ⟨i,hi⟩
  · simp [mean_const]
  have h := card_erase_of_mem hi
  rw [← mul_prod_erase _ _ hi]
  conv_lhs =>
    arg 1
    ext x
    rw [← mul_prod_erase _ _ hi]
  rcases eq_empty_or_nonempty (s.erase i) with h₀|⟨j,hj⟩
  · simp only [h₀,prod_empty]
    simpa [rms,mean_const] using cs (f i) (fun _ => 1)
  have he : s.erase i = {j} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,fun x hx => (Finset.card_le_one (s := s.erase i)).mp (by omega) x hx j hj⟩
  simp only [he,prod_singleton]
  exact cs _ _

theorem constant (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x) (x : Ω) (he : ∀ y, g y = g x) : rms g = g x := by
  rw [rms,show (fun z => g z ^ 2) = (fun _ => g x ^ 2) from funext fun i => by rw [he i],
    mean_const,Real.sqrt_sq (hg _)]

theorem pairwise_bound (s t : Finset V) (ht : t.card ≤ 2) (f : V → Ω → ℝ)
    (hn : ∀ i x, 0 ≤ f i x) (he : ∀ i ∈ s, i ∉ t → ∀ x y, f i x = f i y) :
    mean (fun x => ∏ i ∈ s, f i x) ≤ ∏ i ∈ s, rms (f i) := by
  have hu := inter_subset_right (s₁:=s) (s₂:=t)
  have hh (x : Ω) : (∏ i ∈ s, f i x) =
      (∏ i ∈ s ∩ t, f i x) * ∏ i ∈ s \ t, rms (f i) := by
    rw [← prod_inter_mul_prod_sdiff s t]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact (constant (f i) (hn i) x
      (fun y => he i h₁ h₂ y x)).symm
  simp only [hh]
  rw [meanR,← prod_inter_mul_prod_sdiff s t (fun i => rms (f i))]
  exact mul_le_mul_of_nonneg_right (simple _ ((card_le_card hu).trans ht) f)
    (prod_nonneg fun _ _ => rms_nn _)

end Tensor

end Phase
end Ohmic
