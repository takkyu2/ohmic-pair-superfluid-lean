module

public import Ohmic.HotCompare

/-! Raising selected active vertices by a factor of 32 stays in the same ratio estimate. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

def raise (H : E → Finset V) (N : Ω → ℕ) (R : V → (E → Ω) → ℝ) (S : Finset V)
    (v : V) (x : E → Ω) :=
  if v ∈ S ∧ ¬clear H N v x then 32 * R v x else R v x

omit [DecidableEq E] in
theorem Modest.raised (h : Modest H N 4 R) (S : Finset V) :
    Modest H N 128 (raise H N R S) := by
  refine ⟨fun i x y e => ?_,fun i x hx => ?_,fun i x => ?_,fun i x => ?_⟩
  · simp only [raise,← count_zero,count_uses H N i x y e,h.uses i x y e]
  · simp [raise,hx,h.unit i x hx]
  · unfold raise
    split
    · exact mul_nonneg (by norm_num) (h.nn i x)
    exact h.nn i x
  unfold raise
  split <;> linarith only [h.bound i x,h.nn i x]

omit [DecidableEq E] in
theorem Modest.weaken (h : Modest H N 4 R) : Modest H N 128 R := by
  simpa [show raise H N R ∅ = R by ext; simp [raise]] using h.raised ∅

omit [DecidableEq E] in
theorem swap_raise (H : E → Finset V) (N : Ω → ℕ) (R : V → (E → Ω) → ℝ)
    (S : Finset V) (v : V) : ∀ i, i ≠ v → raise H N R (insert v S) i = raise H N R S i := by
  intro i hi
  funext x
  simp [raise,hi]

variable [Fintype V]

omit [DecidableEq E] in
theorem state_raise {v : V} {S : Finset V} {x : E → Ω}
    (hv : v ∉ S) (hc : ¬clear H N v x) (p : Ω → ℝ) (R : V → (E → Ω) → ℝ) :
    stateWeight p (raise H N R (insert v S)) x = 32 * stateWeight p (raise H N R S) x := by
  rw [stateWeight,stateWeight,← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase
    _ (fun i => raise H N R S i x) (mem_univ v)]
  have he := prod_congr (rfl : univ.erase v = univ.erase v) (fun i hi =>
    congrFun (swap_raise H N R S v i (mem_erase.mp hi).1) x)
  rw [he]
  simp only [raise,mem_insert_self,hv,hc,true_and,not_false_eq_true,ite_true,false_and,ite_false]
  ring

end Ohmic.Phase.Clock.Dyson.Hot
