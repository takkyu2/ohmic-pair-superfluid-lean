module

public import Ohmic.Marginal

/-! A given bin is selected with probability K/B even after tilting by the amplitude squared. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {b B n : ℕ}

theorem uniform_hits (S : Finset (Fin B)) (i j : Fin B) :
    ∑ τ : Order B, bit (i ∈ rotating S τ) = ∑ τ : Order B, bit (j ∈ rotating S τ) := by
  rw [← Equiv.sum_comp (post (Equiv.swap i j))]
  refine sum_congr rfl fun τ _ => ?_
  simp [post,mem_rotating]

theorem sum_hits (S : Finset (Fin B)) (τ : Order B) :
    ∑ i, bit (i ∈ rotating S τ) = (S.card:ℝ) := by
  have h (U : Finset (Fin B)) : ∑ i, bit (i ∈ U) = (U.card:ℝ) := by
    rw [← sum_subset (s₁:=U) (subset_univ U) (f:=fun i => bit (i ∈ U)) (fun i _ hi => bit_false hi)]
    rw [sum_congr (s₂:=U) (g:=fun _ => (1:ℝ)) rfl (fun _ hi => bit_true hi)]
    simp
  rw [h,rotating,card_map]

theorem hits_mass (S : Finset (Fin B)) (i : Fin B) :
    ∑ τ : Order B, bit (i ∈ rotating S τ) =
      (Fintype.card (Order B):ℝ) * (S.card / (B:ℝ)) := by
  have hb : 0 < B := Nat.zero_lt_of_lt i.isLt
  rw [← mul_div_assoc,eq_div_iff (by positivity),mul_comm _ (B:ℝ)]
  calc
    _ = ∑ _j : Fin B, ∑ τ, bit (i ∈ rotating S τ) := by simp [nsmul_eq_mul]
    _ = ∑ j : Fin B, ∑ τ, bit (j ∈ rotating S τ) := sum_congr rfl fun j _ => uniform_hits S i j
    _ = _ := by rw [sum_comm]; simp [sum_hits,nsmul_eq_mul]

theorem Recipe.machine_spread (p : Recipe) (S : Finset (Fin (bins b))) (hS : S.card = p.K)
    (n : ℕ) (J η θ : ℝ) :
    spreadOut (p.machine S n J η θ).p (p.machine S n J η θ).g (p.machine S n J η θ).binsAt
      (p.K / (bins b:ℝ)) := by
  intro i
  refine le_of_eq ?_
  simp only [normalizer,Recipe.machine,liftRaw,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm,sum_comm (f:=fun (_ : Order (bins b)) (y : Tape b n) =>
    uniform (bins b) * bare b J y * p.amplitude b y ^ 2 * (p.K / (bins b:ℝ)))]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_sum,hits_mass,hS,sum_const,card_univ,nsmul_eq_mul]
  ring

end Clock

end Phase
end Ohmic
