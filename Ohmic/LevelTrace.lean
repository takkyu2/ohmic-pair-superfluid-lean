module

public import Ohmic.LevelAction

/-! Diagonal series of the unique bounded evolution in the monomial basis. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {a : ℝ} {r : ℝ → ℝ}

theorem sum_trace (ha : 0 < a) (hr : BM r)
    {A : ℝ → ℕ → ℕ → ℝ} (hA : solves a r A) :
    HasSum (fun n => A 1 n n) (exp (-(a/2) * action a r) / (1-exp (-a))) := by
  rw [hA.unique (solution a hr) ha (right_mem_Icc.mpr zero_le_one)]
  have he := trace ha r
  rw [cost ha hr,show heat a 1 = exp (-a) by simp [heat]] at he
  rw [action_eq a hr,show -(a/2) * (2 * ((∫ t, r t^2 ∂unitTime) - cross a r)) =
      -a * ((∫ t, r t^2 ∂unitTime) - cross a r) by ring]
  exact he

theorem oscillator (ha : 0 < a) (hr : BM r) :
    ∃ A, solves a r A ∧ (∀ B, solves a r B → ∀ t ∈ Icc (0:ℝ) 1, B t = A t) ∧
      HasSum (fun n => A 1 n n) (exp (-(a/2) * action a r) / (1-exp (-a))) :=
  ⟨_,solution a hr,fun _ hB _ ht => hB.unique (solution a hr) ha ht,
    sum_trace ha hr (solution a hr)⟩

end Ohmic.Level
