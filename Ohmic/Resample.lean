module

public import Ohmic.Distance
public import Ohmic.RealSum

/-! Conditional averaging over a subset of independent coordinates. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Tensor

variable {E Ω A : Type} [DecidableEq E]

def mix (s : Finset E) (x y : E → Ω) (e : E) := if e ∈ s then y e else x e

def Uses (s : Finset E) (f : (E → Ω) → A) :=
  ∀ x y, (∀ e ∈ s, x e = y e) → f x = f y

omit [DecidableEq E] in
theorem Uses.mono {s t : Finset E} {f : (E → Ω) → A} (h : Uses s f) (hst : s ⊆ t) :
    Uses t f := fun x y he => h x y (fun i hi => he i (hst hi))

theorem Uses.left {s t : Finset E} {f : (E → Ω) → A} (h : Uses s f) (hd : Disjoint s t)
    (x y : E → Ω) : f (mix t x y) = f x :=
  h _ _ fun _ he => ite_eq_right (disjoint_left.mp hd he)

theorem Uses.right {s t : Finset E} {f : (E → Ω) → A} (h : Uses s f) (ht : s ⊆ t)
    (x y : E → Ω) : f (mix t x y) = f y := h _ _ fun _ he => ite_eq_left (ht he)

def swap (s : Finset E) : ((E → Ω) × (E → Ω)) ≃ ((E → Ω) × (E → Ω)) where
  toFun p := (mix s p.1 p.2,mix s p.2 p.1)
  invFun p := (mix s p.1 p.2,mix s p.2 p.1)
  left_inv p := by ext e <;> by_cases h : e ∈ s <;> simp [mix,h]
  right_inv p := by ext e <;> by_cases h : e ∈ s <;> simp [mix,h]

variable [Fintype E] [Fintype Ω] [Nonempty Ω]

def smooth (s : Finset E) (f : (E → Ω) → ℝ) (x : E → Ω) :=
  mean (fun y => f (mix s x y))

omit [Nonempty Ω] in
theorem Uses.smooth {s t : Finset E} {f : (E → Ω) → ℝ} (h : Uses s f) :
    Uses (s \ t) (Tensor.smooth t f) := by
  intro x y he
  refine congrArg mean (funext fun z => h _ _ fun i hi => ?_)
  by_cases ht : i ∈ t
  · simp [mix,ht]
  simp only [mix,ite_eq_right ht,he i (mem_sdiff.mpr ⟨hi,ht⟩)]

theorem smooth_mean (s : Finset E) (f : (E → Ω) → ℝ) : mean (smooth s f) = mean f := by
  have h := (swap s).sum_comp (fun p : (E → Ω) × (E → Ω) => f p.1)
  simp only [swap,Equiv.coe_fn_mk,Fintype.sum_prod_type] at h
  have h' : mean (fun x => mean (fun _ : E → Ω => f x)) = mean f := by simp [mean_const]
  rw [← h']
  simp only [smooth,mean,← mul_sum,h]

theorem smooth_more (s t : Finset E) (f : (E → Ω) → ℝ) :
    smooth t (smooth s f) = smooth (s ∪ t) f := by
  funext x
  have h := (swap s).sum_comp (fun p : (E → Ω) × (E → Ω) => f (mix (s ∪ t) x p.1))
  have he (y z : E → Ω) : mix (s ∪ t) x (mix s y z) = mix s (mix t x y) z := by
    funext i
    by_cases hi : i ∈ s <;> simp [mix,hi]
  simp only [swap,Equiv.coe_fn_mk,Fintype.sum_prod_type,he] at h
  have h' : mean (fun y => mean (fun _ : E → Ω => f (mix (s ∪ t) x y))) =
      smooth (s ∪ t) f x := by simp [mean_const,smooth]
  rw [← h']
  simp only [smooth,mean,← mul_sum,h]

end Tensor

end Phase
end Ohmic
