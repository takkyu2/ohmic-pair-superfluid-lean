module

public import Ohmic.Barrier

/-! Integer divergence across a cut and blocking by sites with a good label. -/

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

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {U : Finset V} {b : E → V × V} {z : Current E}

def relative (z : Current E) (e : E) := z e true - z e false

def protectedEdges (b : E → V × V) (z : Current E) (U : Finset V) :=
  ∀ e, relative z e ≠ 0 → (b e).1 ∉ U ∧ (b e).2 ∉ U

def indicator (P : V → Prop) (v : V) : ℤ := if P v then 1 else 0

def beside (b : E → V × V) (a : E → ℤ) (v y : V) :=
  ∃ e, a e = 0 ∧ v ∈ corners b e ∧ y ∈ corners b e

def changes (b : E → V × V) (a : E → ℤ) (d : V → ℕ) :=
  ∀ e, a e = 0 → d (b e).2 ≤ d (b e).1 + 1 ∧ d (b e).1 ≤ d (b e).2 + 1

omit [Fintype V] in
theorem beside_bound {a : E → ℤ} {d : V → ℕ} (h : changes b a d) (v y)
    (he : beside b a v y) :
    y ∈ ball (corners b) v ∧ d y ≤ d v + 1 := by
  obtain ⟨e,ha,hv,hy⟩ := he
  refine ⟨Tensor.side hv hy,?_⟩
  rcases mem_corners.mp hv with rfl|rfl <;> rcases mem_corners.mp hy with rfl|rfl
  · omega
  · exact (h _ ha).1
  · exact (h _ ha).2
  omega

omit [Fintype V] [Fintype E] in
theorem stopped {a : E → ℤ} {P : V → Prop} (ht : protectedEdges b z U)
    (h : barrier (beside b a) U P) (e : E) (ha : a e = 0) (he : relative z e ≠ 0) :
    indicator P (b e).1 = indicator P (b e).2 := by
  have hv := ht e he
  have h₁ : (b e).1 ∈ corners b e := mem_corners.mpr (.inl rfl)
  have h₂ : (b e).2 ∈ corners b e := mem_corners.mpr (.inr rfl)
  have hp : P (b e).1 ↔ P (b e).2 :=
    ⟨fun h' => h _ _ h' hv.1 hv.2 ⟨e,ha,h₁,h₂⟩,fun h' => h _ _ h' hv.2 hv.1 ⟨e,ha,h₂,h₁⟩⟩
  simp only [indicator,hp]

theorem dip_sum (x y : V) (g : V → ℤ) :
    ∑ v, dip x y v * g v = g x - g y := by
  simp [dip,sub_mul,ite_mul,sum_sub_distrib]

theorem boundary_flux (b : E → V × V) (j : E → ℤ) (g : V → ℤ) :
    ∑ v, net (flowCharge b) j v * g v = ∑ e, j e * (g (b e).1 - g (b e).2) := by
  simp only [net,sum_mul,mul_assoc,flowCharge]
  rw [sum_comm]
  simp only [← mul_sum,dip_sum]

omit [DecidableEq V] [Fintype V] in
theorem relative_net (A : E → V → ℤ) (z : Current E) (v : V) :
    net A (relative z) v = balance A z (v,true) - balance A z (v,false) := by
  simp only [balance,divergence,net,relative,sub_mul,sum_sub_distrib]

omit [DecidableEq V] [Fintype V] in
theorem open_net {A : E → V → ℤ} {s : Bool} {u : V → ℤ}
    (hd : balance A z + one s u = 0) (v : V) :
    net A (relative z) v = -(orient s) * u v := by
  have ht := congrFun hd (v,true)
  have hf := congrFun hd (v,false)
  rw [relative_net]
  cases s <;> simp [one,orient] at ht hf ⊢ <;> omega

theorem opposite_eq (a : E → ℤ) (z : Current E) :
    opposite a z = tally a (relative z) := by
  simp only [opposite,tally,relative,sub_mul,sum_sub_distrib]

end Clock.Dyson

end Phase
end Ohmic
