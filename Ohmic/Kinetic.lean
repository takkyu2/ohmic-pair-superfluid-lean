module

public import Ohmic.Network

/-! Uniform row bounds on hopping and neutral two-step counts. -/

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

omit [Fintype V] in
theorem symmetric_sum (M : C → C → ℝ) (h : ∀ i j, M i j = M j i) (f : C → ℝ) :
    (∑ i, ∑ j, M i j * ((f i + f j)/2)) = ∑ i, (∑ j, M i j) * f i := by
  have he : (∑ i, ∑ j, M i j * f j) = ∑ i, ∑ j, M i j * f i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [h]
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_mul,he]
  ring

omit [Fintype V] in
theorem totals (M : C → C → C → ℝ) (f : C → ℝ) :
    (∑ i, ∑ j, (∑ k, M i j k) * f j) = ∑ j, (∑ i, ∑ k, M i j k) * f j := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

omit [Fintype C] in
theorem block_sym (i j : C) : T.block i j = T.block j i := by simp [block, eq_comm]

omit [Fintype C] in
theorem neutral_sym (i j k : C) : T.neutral i j k = T.neutral i k j := by
  rw [neutral,neutral,block_sym (T := T) j k,mul_comm (T.B i j)]

omit [Fintype C] in
theorem off_sym (i j k : C) : T.off i j k = T.off i k j := by
  rw [off,off,block_sym (T := T) j k,mul_comm (T.B i j)]

namespace Regular
variable (h : T.Regular K)

include h

theorem neutral_nn (i j k : C) : 0 ≤ T.neutral i j k := by
  unfold neutral block
  split
  · simpa using mul_nonneg (h.nn i j) (h.nn i k)
  · simp

theorem off_nn (i j k : C) : 0 ≤ T.off i j k := by
  unfold off block
  split
  · simp
  · simpa using mul_nonneg (h.nn i j) (h.nn i k)

theorem count_total (j : C) : T.count j + T.other j ≤ K^2 := by
  have hK := (Finset.sum_nonneg fun i _ => h.nn j i).trans (h.rows j)
  rw [count,other,← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (∑ k, T.B i k) * T.B j i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib,Finset.sum_mul,h.sym j i]
      exact Finset.sum_congr rfl fun k _ => by unfold neutral off; ring
    _ ≤ ∑ i, K * T.B j i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h.rows i) (h.nn j i)
    _ ≤ K^2 := by
      rw [← Finset.mul_sum,sq]
      exact mul_le_mul_of_nonneg_left (h.rows j) hK

theorem count_le (j : C) : T.count j ≤ K^2 := by
  have ho : 0 ≤ T.other j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => h.off_nn i j k
  exact (le_add_of_nonneg_right ho).trans (h.count_total j)

theorem other_le (j : C) : T.other j ≤ K^2 := by
  have hn : 0 ≤ T.count j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => h.neutral_nn i j k
  exact (le_add_of_nonneg_left hn).trans (h.count_total j)

variable [MeasurableSpace V]

theorem kin_le (v : C → Packet V p) : T.kinetic v v ≤ K * size v := by
  unfold kinetic size
  let m := fun i => br innerK (v i) (v i)
  calc
    _ ≤ ∑ i, ∑ j, T.B i j * ((m i + m j)/2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ?_ (h.nn i j)
      unfold m
      linarith [(psd_inner _).twice (v i) (v j)]
    _ ≤ _ := by
      rw [symmetric_sum T.B h.sym,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.rows i) ((psd_inner _).nn _)

theorem back_rows (v : C → Packet V p) :
    T.back v ≤ ∑ j, T.count j * br innerK (v j) (v j) := by
  let m := fun j => br innerK (v j) (v j)
  unfold back count
  rw [← totals T.neutral m]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← symmetric_sum _ (neutral_sym (T := T) i) m]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left ?_ (h.neutral_nn ..)
  unfold m
  linarith [(psd_inner _).twice (v j) (v k)]

theorem back_le (v : C → Packet V p) : T.back v ≤ K^2 * size v := by
  apply (h.back_rows v).trans
  rw [size,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.count_le i) ((psd_inner _).nn _)

theorem penalty_nn (v : C → Packet V p) : 0 ≤ T.penalty v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.cost i) ((psd_inner _).nn _)

variable [MeasurableSingletonClass V]

theorem stability {t U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U) (v : C → Packet V p) :
    -(t*K) * size v ≤ T.energy t U v := by
  have he : 0 ≤ T.fieldEnergy v :=
    Finset.sum_nonneg fun _ _ => (psd_energy ..).nn _
  unfold energy
  linarith [mul_nonneg hu (h.penalty_nn v),mul_le_mul_of_nonneg_left (h.kin_le v) ht]

theorem bounded (p : ℝ) {t U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U) :
    BddBelow (T.quotients p t U) := by
  refine ⟨-(t*K),?_⟩
  rintro x ⟨v,hv,rfl⟩
  exact (le_div_iff₀ hv).mpr (h.stability ht hu v)

end Regular

end Net

end Fock
end Ohmic
