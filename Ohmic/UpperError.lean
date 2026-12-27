module

public import Ohmic.Upper
public import Ohmic.LowerError

/-! Upper estimate on all charge blocks and both signs of real trial coefficients. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

def slice (T : Net V C) (r : V → ℝ) (a : C → ℝ) (i : C) :=
  if T.r i = r then a i else 0

omit [Fintype C] in
theorem slice_block (r : V → ℝ) (a : C → ℝ) : T.BlockVector r (T.slice r a) := by
  intro i hi
  by_contra h
  simp [slice,h] at hi

theorem split_norm (T : Net V C) (a : C → ℝ) :
    (∑ r ∈ Finset.univ.image T.r, scalarNorm (T.slice r a)) = scalarNorm a := by
  unfold scalarNorm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (T.r j)]
  · simp [slice]
  · intro r _ hr
    simp [slice,Ne.symm hr]
  · simp

theorem split_cost (T : Net V C) (a : C → ℝ) :
    (∑ r ∈ Finset.univ.image T.r, T.scalarCost (T.slice r a)) = T.scalarCost a := by
  unfold scalarCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (T.r j)]
  · simp [slice]
  · intro r _ hr
    simp [slice,Ne.symm hr]
  · simp

theorem split_hop (T : Net V C) (a : C → ℝ) :
    (∑ r ∈ Finset.univ.image T.r, T.scalarHop (T.slice r a)) = T.scalarHop a := by
  unfold scalarHop
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (T.r j)]
  · by_cases h : T.r j = T.r k
    · simp [slice,h]
    · simp [neutral,block,h]
  · intro r _ hr
    simp [slice,Ne.symm hr]
  · simp

theorem promote (hr : T.Regular K) {e u : ℝ}
    (he : ∀ r a, T.BlockVector r a → (∀ j, 0 ≤ a j) → 0 < scalarNorm a →
      e * scalarNorm a ≤ T.effective u a)
    (a : C → ℝ) : e * scalarNorm a ≤ T.effective u a := by
  let b := fun j => |a j|
  have hn : scalarNorm b = scalarNorm a := by simp [scalarNorm,b]
  have hd : T.scalarCost b = T.scalarCost a := by simp [scalarCost,b]
  have hh : T.scalarHop a ≤ T.scalarHop b := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hr.neutral_nn ..)
    simpa [b,abs_mul] using le_abs_self (a j * a k)
  rw [effective,← hn,← hd]
  apply le_trans _ (sub_le_sub le_rfl hh)
  rw [← split_norm T b,← split_cost T b,← split_hop T b,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases h : 0 < scalarNorm (T.slice r b)
  · exact he r _ (slice_block r b) (fun j => by unfold slice b; split <;> positivity) h
  have ha : ∀ j, T.slice r b j = 0 := fun j => by
    by_contra h0
    exact h (scalarNorm_pos h0)
  simp [scalarNorm,scalarCost,scalarHop,ha]

def rightError (p K M t u : ℝ) :=
  (2*p-1) * J0 (2*p) * (u*A p t * M + t*K) * K^2

theorem J0_pos (hp : 1 < p) : 0 < J0 (2*p) :=
  div_pos one_pos (mul_pos (by linarith) (by linarith))

omit [Fintype V] in
theorem scalar_cost_le {M : ℝ} (hc : ∀ j, T.D j ≤ M) (a : C → ℝ) :
    T.scalarCost a ≤ M * scalarNorm a := by
  rw [scalarCost,scalarNorm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem upper_scalar [Nonempty C] (hr : T.Regular K) (hp : 1 < p)
    {t u M : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hc : ∀ j, T.D j ≤ M) (hz : ∃ j, T.D j = 0) (a : C → ℝ) :
    (T.bottom p t (u*A p t)/A p t - rightError p K M t u) * scalarNorm a ≤
      T.effective u a := by
  have hA := A_pos hp ht
  let U := u * A p t
  have hU : 0 ≤ U := mul_nonneg hu hA.le
  have hE : -(t*K) ≤ T.bottom p t U := T.bottom_ge (hr.stability ht.le hU)
  have hJ := J0_pos hp
  have hz' : 0 ≤ U*M+t*K := add_nonneg (mul_nonneg hU hM) (mul_nonneg ht.le hK)
  refine promote hr ?_ a
  intro r b hb bn bs
  have h := upper_block hr hp ht.le hU hz hb bn bs
  have h1 := scalar_cost_le hc (T.next b)
  rw [← hb.square] at h1
  have h2 := mul_le_mul_of_nonneg_right hE
    (show 0 ≤ T.scalarHop b from hb.square.symm ▸ scalarNorm_nn _)
  have h3 := mul_le_mul_of_nonneg_left (scalar_le hr b) hz'
  have h4 : U*T.scalarCost (T.next b) - T.bottom p t U * T.scalarHop b ≤
      (U*M+t*K)*(K^2*scalarNorm b) := by
    linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 hU]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg t) hJ.le)
  have he : A p t * rightError p K M t u = t^2 * J0 (2*p) * (U*M + t*K) * K^2 := by
    have hd : 0 < 2*p-1 := by linarith
    unfold rightError U A
    field_simp
  apply le_of_mul_le_mul_left _ hA
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ hA.ne',he,effective]
  change (T.bottom p t U - _) * _ ≤ _
  unfold U at *
  linarith only [h,h5]

theorem master_upper [Nonempty C] (hr : T.Regular K) (hp : 1 < p)
    {t u M : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hc : ∀ j, T.D j ≤ M) (hz : ∃ j, T.D j = 0) :
    T.bottom p t (u*A p t)/A p t ≤ T.effectiveEdge u + rightError p K M t u := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ?_ ?_
  · exact ⟨_,fun _ => 1,by simp [scalarNorm,Fintype.card_pos],rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (le_div_iff₀ ha).mpr (upper_scalar hr hp ht hu hK hM hc hz a)

end Net

end Fock
end Ohmic
