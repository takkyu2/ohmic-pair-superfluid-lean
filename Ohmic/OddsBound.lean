module

public import Ohmic.Posterior

/-! Bound a current event by a necessary event on site labels measured in the projected ensemble. -/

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

variable {X V E Ω : Type} [AddCommGroup X] [Fintype X]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
    {b n K : ℕ} {ε J T w r a c : ℝ} {d : Device Ω b n} {φ : E → Ω → Ch X}
    {k : E → X → ℝ} {H : E → Finset V} {A : E → V → ℤ} {Q : V → (E → Ω) → ℝ}
    {rev : Ω ≃ Ω} {t : Time (bins b) n → ℝ}

variable (h : Control d H A Q J T w r ε c t K φ k rev)
include h

theorem law_nn (U) : 0 ≤ projectedLaw d φ H Q ε U :=
  mean_lower fun x => mul_nonneg (coin_nn h.εpos.le h.εlt.le U) (h.pos U x).le

theorem law_odds (ho : 2*ε ≤ a*(1-ε)) : Odds.high (projectedLaw d φ H Q ε) a := by
  intro x U hx
  rw [projectedLaw,projectedLaw,← meanL]
  exact mean_mono (h.odds ho hx)

omit [Fintype X] [DecidableEq E] [Nonempty Ω] in
theorem law_nonnegative (U) (y) : 0 ≤ siteLaw d H Q ε U y :=
  mul_nonneg (prod_nonneg fun _ _ => h.temp.nn _) (prod_nonneg fun i _ => h.nn U i _)

theorem law_bound (ψ : Ch X) (F : (E → Ω) → Prop) (G : Finset V → Prop)
    (hf : ∀ y, F y → totalChar φ y * ψ = 1)
    (hg : ∀ U y, siteLaw d H Q ε U y ≠ 0 → F y → G U) :
    ∑ y, stateWeight d.p Q y * bit (F y) ≤ eventSum (projectedLaw d φ H Q ε) G := by
  rw [siteLaw_sum d H Q h.εpos,eventSum]
  refine sum_le_sum fun U _ => ?_
  by_cases hu : G U
  · rw [bit_true hu,mul_one,projectedLaw]
    change _ ≤ mean (fun x => coin ε U * value d.p φ (label (d.lower H) Q ε U) x)
    rw [meanL]
    refine mul_le_mul_of_nonneg_left ?_ (coin_nn h.εpos.le h.εlt.le _)
    exact project_bound (h.dual.expand (h.invariant U)) (fun x => (h.pos U x).le)
      (law_nonnegative h U) ψ F hf
  have hz : ∑ y, siteLaw d H Q ε U y * bit (F y) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_cases he : siteLaw d H Q ε U y = 0
    · rw [he,zero_mul]
    rw [bit_false (mt (hg U y he) hu),mul_zero]
  rw [hz,mul_zero,bit_false hu,mul_zero]

end Clock.Dyson

end Phase
end Ohmic
