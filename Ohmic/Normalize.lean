module

public import Ohmic.ComplexRatio

/-! Complex edge normalization and the local response of the normalized partition function. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {E V Ω : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Fintype Ω] {H : E → Finset V} {g : Ω → ℝ} {p q : E → Ω → ℂ}
    {Q : V → (E → Ω) → ℝ}

def edgeMass (g : Ω → ℝ) (p : E → Ω → ℂ) (i : E) :=
  ∑ z, p i z * (g z : ℂ)^2

def normalizedEdge (g : Ω → ℝ) (p : E → Ω → ℂ) (i : E) (y : Ω) :=
  p i y / edgeMass g p i

def full (p : E → Ω → ℂ) (Q : V → (E → Ω) → ℝ) :=
  moment p (liftSite Q) univ

omit [Fintype E] [DecidableEq E] in
theorem centered (h : ∀ e, edgeMass g p e ≠ 0) : NormalAt (normalizedEdge g p) g := by
  intro e
  simp only [normalizedEdge,div_mul_eq_mul_div,← sum_div]
  exact div_self (h e)

theorem restore_product (H : E → Finset V) (Q : V → (E → Ω) → ℝ) (h : ∀ e, edgeMass g p e ≠ 0) :
    full p Q = LocalSum.z (activity H g (normalizedEdge g p) Q) univ *
      ∏ e, edgeMass g p e := by
  have hn : (∏ i, edgeMass g p i) ≠ 0 := prod_ne_zero_iff.mpr fun e _ => h e
  rw [ref_expand]
  simp only [full,moment,eval,Tensor.weight,normalizedEdge,prod_div_distrib,div_mul_eq_mul_div,
    ← sum_div,div_mul_cancel₀ _ hn]

theorem outside_edge {e : E} (h : ∀ i, i ≠ e → p i = q i)
    (hg : ∀ i, edgeMass g p i ≠ 0) (hg' : ∀ i, edgeMass g q i ≠ 0)
    (hc : ∀ e, (H e).card = 2) (hr : ∀ i, Uses (Thin.incident H i) (Q i))
    (S : Finset V) (hs : Disjoint S (H e)) :
    activity H g (normalizedEdge g p) Q S = activity H g (normalizedEdge g q) Q S := by
  refine block_marginal (ref_swap H g) (ref_uses H g) (variation_uses hr g)
    (normalized hc (centered hg)) (normalized hc (centered hg')) ?_
  intro i hi
  have he : i ≠ e := by
    rintro rfl
    obtain ⟨x,hx⟩ := mem_touch.mp hi
    obtain ⟨hs',ht'⟩ := mem_inter.mp hx
    exact disjoint_left.mp hs hs' ht'
  funext z
  simp only [normalizedEdge,edgeMass,h i he]

theorem prod_ratio (g : Ω → ℝ) {e : E} (h : ∀ i, i ≠ e → p i = q i)
    {B : ℝ} (he : ‖edgeMass g p e‖ ≤ B * ‖edgeMass g q e‖) :
    ‖∏ i, edgeMass g p i‖ ≤ B * ‖∏ i, edgeMass g q i‖ := by
  have hh : ∏ i ∈ univ.erase e, ‖edgeMass g p i‖ =
      ∏ i ∈ univ.erase e, ‖edgeMass g q i‖ :=
    prod_congr rfl fun i hi => by simp only [edgeMass,h i (mem_erase.mp hi).1]
  rw [norm_prod,norm_prod,← mul_prod_erase _ _ (mem_univ e),
    ← mul_prod_erase univ (fun i => ‖edgeMass g q i‖) (mem_univ e),hh,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (prod_nonneg fun _ _ => norm_nonneg _)

end Clock.Dyson

end Phase
end Ohmic
