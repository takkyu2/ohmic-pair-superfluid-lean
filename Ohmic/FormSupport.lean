module

public import Ohmic.FormData
public import Ohmic.Binding

/-! Closed states obey every affine lower support from a change of onsite cost. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {V C : Type} [Fintype V] [Fintype C] [MeasurableSpace V] [MeasurableSingletonClass V]
variable {p t U K : ℝ} {T : Net V C}

theorem change_cost [Nonempty C] (hr : T.Regular K) (ht : 0 ≤ t)
    {z E D W : ℝ} (hw : 0 ≤ W) (h : (z,E,D) ∈ closedData T p t U) :
    T.bottom p t W * z ≤ E + (W-U)*D := by
  let S := {q : ℝ × ℝ × ℝ | T.bottom p t W * q.1 ≤ q.2.1 + (W-U)*q.2.2}
  have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  refine (closure_minimal ?_ hc) h
  rintro _ ⟨v,rfl⟩
  change _ ≤ T.energy t U v + (W-U)*T.penalty v
  refine (hr.estimate ht hw v).trans_eq ?_
  unfold energy
  ring

variable {J : V → V → ℝ} {u z E D : ℝ}

theorem pair_range
    (h : (z,E,D) ∈ closedData (pairNet J) p t U) : 0 ≤ D ∧ D ≤ z := by
  let S := {q : ℝ × ℝ × ℝ | 0 ≤ q.2.2 ∧ q.2.2 ≤ q.1}
  have hc : IsClosed S := by
    simp only [S,Set.ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine (closure_minimal ?_ hc) h
  rintro _ ⟨v,rfl⟩
  constructor
  · refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ((psd_inner _).nn _)
    change 0 ≤ point i.1 i.2
    unfold point
    split <;> norm_num
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left ((psd_inner _).nn _) (max_site J i)

end Ohmic.Fock.Friedrichs
