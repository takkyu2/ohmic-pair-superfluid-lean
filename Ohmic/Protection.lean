module

public import Ohmic.OddsBound

/-! Any good endpoint forces equality of the two edge currents with no congruence error. -/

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

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {b n K : ℕ} {ε J η θ : ℝ} {d : Device Ω b n} {Q : V → (E → Ω) → ℝ}
    {a : E → V × V} {U : Finset V} {y : E → Ω}

omit [DecidableEq E] in
theorem good_edge {H : E → Finset V} (hu : siteLaw d H Q ε U y ≠ 0)
    {i : V} (hi : i ∈ U) {e : E} (he : i ∈ H e) :
    d.g (y e) ≠ 0 := by
  have hv : label (d.lower H) Q ε U i y ≠ 0 :=
    prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) i (mem_univ _)
  rw [label,ite_eq_left hi,Device.lower,gate] at hv
  exact prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hv)) e
    (mem_filter.mpr ⟨mem_univ _,he⟩)

omit [DecidableEq E] in
theorem shielded {p : Recipe} {S : Finset (Fin (bins b))} (h : p.Valid b n)
    {Q : V → (E → Hidden b n) → ℝ} {y : E → Hidden b n}
    (hu : siteLaw (p.machine S n J η θ) (corners a) Q ε U y ≠ 0) :
    protectedEdges a (flows (p.reveal S ∘ y)) U := by
  intro e he
  have hh (i : V) (hi : i ∈ corners a e) : i ∉ U := by
    intro hx
    have hg : p.amplitude b (y e).2.2 ≠ 0 := good_edge hu hx hi
    exact he (p.reveal_balanced S (z:=y e)
      (Recipe.support (lt_of_le_of_ne (h.amplitude_nn _) (Ne.symm hg))))
  exact ⟨hh _ (mem_corners.mpr (.inl rfl)),hh _ (mem_corners.mpr (.inr rfl))⟩

theorem finite_hidden (m : Matter) (n : ℕ) (p : Recipe)
    (S : Finset (Fin (bins m.b))) (H : E → Finset V) (A : E → V → ℤ)
    (F : Current E → ℝ) :
    finiteSum H A m n F = ∑ y : E → Hidden m.b n,
      stateWeight (liftRaw m.b m.J) (p.observe S m.d H A m.w m.C) y *
        F (flows (p.reveal S ∘ y)) := by
  have he := product_push (E:=E) (p.raw_eq (n:=n) m.J S) (fun x =>
    factors H A m x * F (flows x))
  simp only [finiteSum,Matter.weight,stateWeight,mul_assoc]
  exact he.symm

omit [DecidableEq V] [DecidableEq E] in
theorem hidden_total {p : Recipe} {S : Finset (Fin (bins b))}
    (A : E → V → ℤ) (k : ℕ) (y : E → Hidden b n) :
    totalChar (p.dualRead S (species A k true) (species A k false)) y =
      harmonic k (balance A (flows (p.reveal S ∘ y))) :=
  phase_pair A k (flows (p.reveal S ∘ y))

end Clock.Dyson

end Phase
end Ohmic
