module

public import Ohmic.Labels
public import Ohmic.Shield

/-! Factorizing disjoint activities without ever dividing by a site or half-edge amplitude. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E V Ω : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] {R : Type} [CommSemiring R]
    {p q : E → Ω → R} {D X : V → (E → Ω) → R}
    {H : E → Finset V} {S T : Finset V}

def selectSite (D X : V → (E → Ω) → R) (S : Finset V) (v : V) (x : E → Ω) :=
  if v ∈ S then X v x else D v x

def block (p : E → Ω → R) (D X : V → (E → Ω) → R) (S : Finset V) :=
  moment p (selectSite D X S) univ

theorem block_empty (p : E → Ω → R) (D X : V → (E → Ω) → R) :
    block p D X ∅ = moment p D univ := by
  simp [block,show selectSite D X ∅ = D by ext; simp [selectSite]]

theorem swap_block
    (hs : ∀ i s x y, D i (mix s x y) * D i (mix s y x) = D i x * D i y)
    (hd : ∀ i, Uses (Thin.incident H i) (D i)) (hx : ∀ i, Uses (Thin.incident H i) (X i))
    (hdis : Disjoint S T) (hsep : Disjoint (touching H S) (touching H T))
    (he : ∀ i ∈ touching H T, p i = q i) (hq : moment q D univ = 1) :
    block p D X (S ∪ T) = block p D X S * block q D X T := by
  let s := touching H T
  let b (U : Finset V) (x : E → Ω) := ∏ i, selectSite D X U i x
  have hw (x y : E → Ω) :
      weight p (mix s x y) * weight q (mix s y x) = weight p x * weight q y := by
    simp only [weight,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      by_cases h : i ∈ s
      · simp [mix,h,he i h,mul_comm]
      simp [mix,h]
  have hb (x y : E → Ω) :
      b (S ∪ T) (mix s x y) * b ∅ (mix s y x) = b S x * b T y := by
    simp only [b,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · have hi' : i ∉ T := disjoint_left.mp hdis hi
      have h₀ : Disjoint (Thin.incident H i) s :=
        hsep.mono_left fun e he' => mem_biUnion.mpr ⟨i,hi,he'⟩
      simp [selectSite,hi,hi',(hx i).left h₀,(hd i).left h₀]
    by_cases hi' : i ∈ T
    · have h₀ : Thin.incident H i ⊆ s := fun e he' => mem_biUnion.mpr ⟨i,hi',he'⟩
      simp [selectSite,hi,hi',(hx i).right h₀,(hd i).right h₀,mul_comm]
    simp only [selectSite,mem_union,hi,hi',notMem_empty,or_self,ite_false]
    exact hs i s x y

  have hh := (swap s).sum_comp (fun z : (E → Ω) × (E → Ω) =>
    weight p z.1 * weight q z.2 * (b (S ∪ T) z.1 * b ∅ z.2))
  have hmul (u v x y : R) : u * v * (x * y) = u * x * (v * y) := mul_mul_mul_comm ..
  simp only [swap,Equiv.coe_fn_mk,Fintype.sum_prod_type,hw,hb] at hh
  simp only [hmul (weight p _) (weight q _) (b _ _) (b _ _),← mul_sum,← sum_mul] at hh
  change block p D X S * block q D X T = block p D X (S ∪ T) * block q D X ∅ at hh
  rw [block_empty,hq,mul_one] at hh
  exact hh.symm

theorem block_unit (hp : moment p D univ = 1) : block p D X ∅ = 1 :=
  (block_empty p D X).trans hp

theorem block_marginal (hs : ∀ i s x y, D i (mix s x y) * D i (mix s y x) = D i x * D i y)
    (hd : ∀ i, Uses (Thin.incident H i) (D i)) (hx : ∀ i, Uses (Thin.incident H i) (X i))
    (hp : moment p D univ = 1) (hq : moment q D univ = 1)
    (he : ∀ i ∈ touching H S, p i = q i) :
    block p D X S = block q D X S := by
  simpa only [empty_union,block_unit hp,one_mul] using swap_block (S:=∅) hs hd hx
    (by simp) (by simp [touching]) he hq

theorem block_factor (hs : ∀ i s x y, D i (mix s x y) * D i (mix s y x) = D i x * D i y)
    (hd : ∀ i, Uses (Thin.incident H i) (D i)) (hx : ∀ i, Uses (Thin.incident H i) (X i))
    (hp : moment p D univ = 1) (hst : Disjoint S T) (hsep : Disjoint (LocalSum.rim (near H) S) T) :
    block p D X (S ∪ T) = block p D X S * block p D X T :=
  swap_block hs hd hx hst (readers_disjoint hst hsep) (fun _ _ => rfl) hp

end Tensor

end Phase
end Ohmic
