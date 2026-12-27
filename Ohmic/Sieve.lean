module

public import Ohmic.Peel

/-! Removal of all angles inside a good-site set leaves a safe density. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor Function

variable {E V Ω X : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] [AddCommGroup X] [Fintype X] {b n : ℕ}
    {d : Device Ω b n} {φ : E → Ω → Ch X} {k : E → X → ℝ}
    {H : E → Finset V} {Q : V → (E → Ω) → ℝ} {U : Finset V} {e : E} {S : Finset E}

def mask (φ : E → Ω → Ch X) (S : Finset E) (i : E) (z : Ω) :=
  if i ∈ S then 1 else φ i z

omit [Fintype X] in
theorem erase_angle (hφ : Splits d φ k) (he : e ∉ S)
    (hc : (H e).card = 2) (h : H e ⊆ U) (hr : ∀ i, Uses (Thin.incident H i) (Q i))
    (ε : ℝ) (x : X) :
    value d.p (mask φ S) (label (d.lower H) Q ε U) x =
      k e x * value d.p (mask φ (insert e S)) (label (d.lower H) Q ε U) x := by
  let f := liftSite (label (d.lower H) Q ε U)
  let p (T) := paint d.p (mask φ T) x
  have hh : moment (p S) f univ = (k e x:ℂ) * moment (p (insert e S)) f univ := by
    rw [moment,moment,Tensor.eval,Tensor.eval,mul_sum]
    apply sum_update e
    intro y
    obtain ⟨g,hg⟩ := peel d hc h hr ε y
    let a := ∏ i ∈ univ.erase e, p S i (y i)
    have hw (z) : Tensor.weight (p S) (update y e z) = paint d.p φ x e z * a := by
      rw [Tensor.weight,← mul_prod_erase _ _ (mem_univ e),update_self]
      exact congrArg₂ (· * ·) (by simp [p,paint,mask,he])
        (prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1])
    have hw' (z) : Tensor.weight (p (insert e S)) (update y e z) = (d.p z:ℂ) * a := by
      rw [Tensor.weight,← mul_prod_erase _ _ (mem_univ e),update_self]
      exact congrArg₂ (· * ·) (by simp [p,paint,mask,one_apply])
        (prod_congr rfl fun i hi => by simp [p,paint,
          mask,(mem_erase.mp hi).1])
    simp only [f,hw,hw',hg,mul_assoc,mul_left_comm a ((d.g _:ℂ)^2),← mul_sum]
    convert hφ e x (fun t => a * g t) using 1
  have heq := congrArg Complex.re hh
  simpa [value,pressure,f,p] using heq

omit [Fintype X] in
theorem remove_angles (hφ : Splits d φ k) (hc : ∀ e, (H e).card = 2)
    (hr : ∀ i, Uses (Thin.incident H i) (Q i))
    (ε : ℝ) (x : X) (hs : S ⊆ Thin.inside H U) :
    value d.p φ (label (d.lower H) Q ε U) x =
      (∏ e ∈ S, k e x) * value d.p (mask φ S) (label (d.lower H) Q ε U) x := by
  induction S using Finset.induction_on with
  | empty =>
    have hm : mask φ ∅ = φ := by ext; simp [mask]
    rw [hm,prod_empty,one_mul]
  | @insert e S he ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hs
    rw [ih h₂,erase_angle hφ he (hc e) (mem_filter.mp h₁).2 hr ε x,prod_insert he]
    ring

omit [Fintype X] in
theorem good_residual {a : ℝ} (ha : 0 ≤ a) (s : Scale) (χ : E → Ch X)
    (hφ : Splits d φ (fun e x => a * bond s.active (χ e) x))
    (hc : ∀ e, (H e).card = 2) (hr : ∀ i, Uses (Thin.incident H i) (Q i))
    (ε : ℝ) (hp : ∀ z, 0 ≤ d.p z) (hn : ∀ i x, 0 ≤ label (d.lower H) Q ε U i x) :
    ∃ u, Safe u ∧ value d.p φ (label (d.lower H) Q ε U) =
      Probe.edgeSet (fun i => bond s.active (χ i)) (Thin.inside H U) * u := by
  let S := Thin.inside H U
  let F := value d.p (mask φ S) (label (d.lower H) Q ε U)
  refine ⟨fun x => a ^ S.card * F x, (value_safe hp _ hn).scale (pow_nonneg ha _),?_⟩
  funext x
  rw [remove_angles hφ hc hr ε x (Subset.refl _),prod_mul_distrib,prod_const]
  exact mul_assoc .. |>.trans (mul_left_comm ..)

end Clock

end Phase
end Ohmic
