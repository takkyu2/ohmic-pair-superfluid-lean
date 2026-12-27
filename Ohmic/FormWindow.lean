module

public import Ohmic.FormData

/-! Extending near-minimizer bounds to every point in the closure of the joint data. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {V C : Type} [Fintype V] [Fintype C] [MeasurableSpace V] [MeasurableSingletonClass V]
variable {p t U K : ℝ} {T : Net V C}

/-- The energy allowance is absolute. The contact count is divided by k times the norm squared. -/
def contactWindow (T : Net V C) (p t U δ k a b : ℝ) : Prop :=
  ∀ z E D : ℝ, (z,E,D) ∈ closedData T p t U → 0 < z → E < (T.bottom p t U + δ) * z →
    a ≤ D / (k*z) ∧ D / (k*z) ≤ b

theorem extend_bounds {δ k a b : ℝ} (hk : 0 < k)
    (h : ∀ v : Wave V C p, 0 < size v →
      T.energy t U v ≤ (T.bottom p t U + δ) * size v →
      a ≤ T.penalty v / (k*size v) ∧ T.penalty v / (k*size v) ≤ b) :
    contactWindow T p t U δ k a b := by
  let r := T.bottom p t U + δ
  let S := {q : ℝ × ℝ × ℝ | q.1 ≤ 0 ∨ r * q.1 ≤ q.2.1 ∨
    (a * (k*q.1) ≤ q.2.2 ∧ q.2.2 ≤ b * (k*q.1))}
  have hc : IsClosed S := by
    simp only [S,Set.ofPred_or,Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).union
      ((isClosed_le (by fun_prop) (by fun_prop)).union
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))))
  have he : closedData T p t U ⊆ S := by
    refine closure_minimal ?_ hc
    rintro _ ⟨v,rfl⟩
    by_cases h₁ : 0 < size v
    · refine Or.inr ?_
      by_cases h₂ : r * size v ≤ T.energy t U v
      · exact Or.inl h₂
      have hx := mul_pos hk h₁
      have hb := h v h₁ (le_of_not_ge h₂)
      exact Or.inr ⟨(le_div_iff₀ hx).mp hb.1,(div_le_iff₀ hx).mp hb.2⟩
    exact Or.inl (le_of_not_gt h₁)
  intro z E D hz hp hE
  obtain h₁|h₂|⟨ha,hb⟩ := he hz
  · exact False.elim (hp.not_ge h₁)
  · exact False.elim (hE.not_ge h₂)
  exact ⟨(le_div_iff₀ (mul_pos hk hp)).mpr ha,(div_le_iff₀ (mul_pos hk hp)).mpr hb⟩

end Ohmic.Fock.Friedrichs
