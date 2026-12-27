module

public import Ohmic.Sieve

/-! Recombine site labels without perturbing any microscopic weights. -/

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

variable {E V Ω X : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [AddCommGroup X] {ε r : ℝ} {U : Finset V} {v : V}

def coin (ε : ℝ) (U : Finset V) := ∏ i, if i ∈ U then 1-ε else ε

theorem coin_nn (he : 0 ≤ ε) (he' : ε ≤ 1) (U : Finset V) : 0 ≤ coin ε U :=
  prod_nonneg fun _ _ => by split <;> linarith

theorem coin_step (ε : ℝ) (hv : v ∉ U) :
    (1-ε) * coin ε U = ε * coin ε (insert v U) := by
  have ha : (∏ i ∈ univ.erase v, if i ∈ U then 1-ε else ε) =
      ∏ i ∈ univ.erase v, if i ∈ insert v U then 1-ε else ε :=
    prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  rw [coin,coin,← mul_prod_erase _ _ (mem_univ v),
    ← mul_prod_erase univ (fun i => if i ∈ insert v U then 1-ε else ε) (mem_univ v),
    ha,ite_eq_right hv,ite_eq_left (mem_insert_self ..),mul_left_comm]

theorem coin_transfer (he : 0 < ε) (he' : ε < 1) (hs : 2*ε ≤ r*(1-ε)) (hv : v ∉ U)
    {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 2*y) :
    coin ε U * x ≤ r * (coin ε (insert v U) * y) := by
  refine (mul_le_mul_of_nonneg_left h (coin_nn he.le he'.le U)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left ?_ (sub_pos.mpr he')) hy
  rw [← mul_assoc,coin_step ε hv]
  linarith only [mul_le_mul_of_nonneg_right hs (coin_nn he.le he'.le (insert v U))]

omit [Fintype E] [DecidableEq E] [Fintype Ω] in
theorem label_product (G Q : V → (E → Ω) → ℝ) (he : 0 < ε) (y : E → Ω) :
    ∑ U, coin ε U * (∏ i, label G Q ε U i y) = ∏ i, Q i y := by
  let a (i) := (1-ε)*G i y
  let b (i) := ε*(G i y + (Q i y - G i y)/ε)
  have h (U : Finset V) :
      coin ε U * (∏ i, label G Q ε U i y) = (∏ i ∈ U, a i) * ∏ i ∈ univ \ U, b i := by
    rw [coin,← prod_mul_distrib,← Finset.prod_sdiff (s₁:=U) (subset_univ U),mul_comm]
    exact congrArg₂ (· * ·)
      (prod_congr rfl fun i hi => by simp [hi,label,a])
      (prod_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2,label,b])
  rw [← prod_congr (f:=fun i => a i + b i) (s₁:=univ) (s₂:=univ) rfl
    (show ∀ i ∈ (univ : Finset V), a i + b i = Q i y by
      intro i _
      unfold a b
      rw [mul_add,mul_div_cancel₀ _ he.ne']
      ring),prod_add]
  exact sum_congr rfl fun i _ => h i

def layer (p : Ω → ℝ) (φ : E → Ω → Ch X) (G Q : V → (E → Ω) → ℝ) (ε : ℝ)
    (U : Finset V) (x : X) := coin ε U * value p φ (label G Q ε U) x

theorem layers_sum (p : Ω → ℝ) (φ : E → Ω → Ch X) (G Q : V → (E → Ω) → ℝ) (he : 0 < ε) :
    value p φ Q = ∑ U, layer p φ G Q ε U := by
  funext x
  simp only [Finset.sum_apply,layer,value,pressure,weighted_terms,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,stateWeight,mul_sum]
  rw [sum_comm (f:=fun U y => coin ε U *
    (((∏ i, p (y i)) * ∏ v, label G Q ε U v y) * (totalChar φ y x).re))]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc,mul_comm (coin _ _) (∏ i, p (y i)),← sum_mul]
  simp only [mul_assoc,← mul_sum]
  rw [label_product G Q he]

end Clock

end Phase
end Ohmic
