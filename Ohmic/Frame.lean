module

public import Ohmic.Simultaneous

/-! Restrict weighted averages to the observed edges, and forget auxiliary random marks. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E Ω Λ : Type} [Fintype E] [Fintype Ω] [Fintype Λ]

def law (p : Ω → ℝ) (x : E → Ω) := ∏ e, p (x e)

theorem sum_push {p : Ω → ℝ} {q : Λ → ℝ} {π : Ω → Λ}
    (h : ∀ z, ∑ y, p y * bit (π y = z) = q z) (f : Λ → ℝ) :
    ∑ y, p y * f (π y) = ∑ z, q z * f z := by
  simp only [← h,sum_mul]
  rw [sum_comm (f:=fun z y => p y * bit (π y = z) * f z)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (π y)]
  · simp [bit]
  · exact fun z _ hz => by rw [bit_false hz.symm,mul_zero,zero_mul]
  simp

theorem product_push [DecidableEq E] {p : Ω → ℝ} {q : Λ → ℝ} {π : Ω → Λ}
    (h : ∀ z, ∑ y, p y * bit (π y = z) = q z) (f : (E → Λ) → ℝ) :
    ∑ x : E → Ω, law p x * f (π ∘ x) = ∑ z, law q z * f z := by
  refine sum_push (π:=fun x => π ∘ x) ?_ f
  intro z
  have he (x : E → Ω) : bit (π ∘ x = z) = ∏ i, bit (π (x i) = z i) := by
    rw [funext_iff,bit_all]
    rfl
  simp only [law,he,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => p y * bit (π y = z i))]
  simp only [h]

variable [DecidableEq E] [Nonempty Ω]

def density (p : Ω → ℝ) (_ : E) (y : Ω) := Fintype.card Ω * p y
def restrict (s : Finset E) (x : E → Ω) (i : s) := x i

theorem mean_dens (s : Finset E) (p : E → Ω → ℝ) :
    mean (dens p s) = ∏ e ∈ s, mean (p e) := by
  let f (e : E) (y : Ω) := if e ∈ s then p e y else 1
  have he (x : E → Ω) : dens p s x = ∏ e, f e (x e) := by
    simp [f,dens]
  have hm (i : E) : mean (f i) = if i ∈ s then mean (p i) else 1 := by
    by_cases h : i ∈ s <;> simp [f,h,mean_const]
  have hh : mean (dens p s) = ∏ i, mean (f i) := by
    simp only [mean,he,← Fintype.prod_sum f,prod_mul_distrib,prod_const,card_univ]
    simp
  rw [hh]
  simp [hm]

theorem mean_push (s : Finset E) (p : Ω → ℝ) (f : (s → Ω) → ℝ) :
    mean (fun x => dens (density p) s x * f (restrict s x)) =
      ∑ z : s → Ω, law p z * f z := by
  let w : (E → Ω) → ℝ := fun x => (Fintype.card (E → Ω):ℝ)⁻¹ * dens (density p) s x
  rw [mean,mul_sum]
  simp only [← mul_assoc]
  refine sum_push (p:=w) (π:=restrict s) ?_ f
  intro z
  let g (e : E) (i : Ω) := if h : e ∈ s then
    density p e i * bit (i = z ⟨e,h⟩) else 1
  have he (x : E → Ω) : dens (density p) s x * bit (restrict s x = z) = dens g s x := by
    rw [funext_iff,bit_all]
    unfold dens
    rw [← prod_attach,← prod_attach (s:=s) (f:=fun e => g e (x e))]
    change (∏ i : s, density p i.val (x i.val)) * _ = ∏ i : s, g i.val (x i.val)
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp [g,i.property,restrict]
  have hh (i : s) : mean (g i) = p (z i) := by
    simp only [mean,g,dite_eq_left i.property]
    rw [sum_eq_single (z i)]
    · simp [density,bit,Fintype.card_ne_zero]
    · exact fun y _ hy => by rw [bit_false hy,mul_zero]
    simp
  simp only [w,mul_assoc,he,← mul_sum]
  rw [← mean,mean_dens,← prod_attach]
  exact prod_congr rfl fun i _ => hh i

end Tensor

end Phase
end Ohmic
