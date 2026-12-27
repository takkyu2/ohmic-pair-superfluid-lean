module

public import Ohmic.Trial
public import Ohmic.Effective

/-! Energy, norm and contact of the trial packet. Only the one-hop term is inserted. -/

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

open Return

variable [MeasurableSpace V] [MeasurableSingletonClass V]
    {r : V → ℝ} {a : C → ℝ} (h : NNReal) (n : ℕ)

theorem dressed_size (ha : T.BlockVector r a) (hr : T.Regular K) (hp : 0 ≤ p) (t : ℝ)
    (i : C) :
    br innerK (T.dressed r a p t h n i) (T.dressed r a p t h n i) =
      a i ^ 2 + t^2 * J (2*p) h n * (T.next a i)^2 := by
  by_cases hx : T.next a i = 0
  · simp [dressed,trial,halo,hx,sq]
  have he := (ha.disjoint hr i).resolve_right hx
  have hu := chi_inner h n (T.r i) r hp (ha.neighbor hr hx)
  simp only [dressed,trial,halo,he,zero_smul,zero_add,br_smul,br_smul']
  rw [hu]
  ring

theorem dressed_total (ha : T.BlockVector r a) (hr : T.Regular K) (hp : 0 ≤ p) (t : ℝ) :
    size (T.dressed r a p t h n) =
      scalarNorm a + t^2 * J (2*p) h n * T.scalarHop a := by
  rw [ha.square]
  simp only [size,dressed_size h n ha hr hp,scalarNorm,Finset.sum_add_distrib,Finset.mul_sum]

theorem dressed_cost (ha : T.BlockVector r a) (hr : T.Regular K) (hp : 0 ≤ p) (t : ℝ) :
    T.penalty (T.dressed r a p t h n) =
      T.scalarCost a + t^2 * J (2*p) h n * T.scalarCost (T.next a) := by
  simp only [penalty,dressed_size h n ha hr hp, scalarCost, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dressed_field (ha : T.BlockVector r a) (hr : T.Regular K) (hp : 0 < p) (t : ℝ) :
    T.relativeField r (T.dressed r a p t h n) ≤ t^2 * I (2*p) h n * T.scalarHop a := by
  rw [ha.square,scalarNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : T.next a i = 0
  · have he : a i = 0 ∨ T.r i = r := or_iff_not_imp_left.mpr (ha i)
    rcases he with hi|hi
    · simp [dressed,trial,halo,hx,hi]
    · simp [dressed,trial,halo,hx,relative,energyK,shifted,vacuum,offset,hi]
  have he := (ha.disjoint hr i).resolve_right hx
  have hu := chi_energy h n (T.r i) r hp (ha.neighbor hr hx)
  simp only [dressed,trial,halo,he,zero_smul,zero_add,br_smul,br_smul']
  change t * (T.next a i * (t * (T.next a i *
    br (energyK (src (T.r i) r)) _ _))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (t * T.next a i))]

theorem kin_mixed (hr : T.Regular K) (p : ℝ) (r : V → ℝ) (a : C → ℝ) :
    T.kinetic (trial a p) (T.halo r a p h n) = I (2*p) h n * scalarNorm (T.next a) := by
  rw [kinetic,Finset.sum_comm,scalarNorm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq]
  conv_rhs => arg 2; arg 1; rw [Net.next]
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trial,halo,br_smul,br_smul',vac_chi h n (T.r i) r p,hr.sym j i]
  ring

omit [MeasurableSingletonClass V] in
theorem kin_swap (hr : T.Regular K) (v w : C → Packet V p) :
    T.kinetic v w = T.kinetic w v := by
  rw [kinetic,kinetic,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hr.sym j i,(psd_inner _).swap]

theorem dressed_kin (ha : T.BlockVector r a) (hr : T.Regular K) (hn : ∀ i, 0 ≤ a i)
    (p t : ℝ) :
    2*t * I (2*p) h n * T.scalarHop a ≤
      T.kinetic (T.dressed r a p t h n) (T.dressed r a p t h n) := by
  let w : C → Packet V p := trial a p
  let z := T.halo r a p h n
  have he : T.kinetic (T.dressed r a p t h n) (T.dressed r a p t h n) =
      T.kinetic w w + t * T.kinetic w z + t * T.kinetic z w + t^2 * T.kinetic z z := by
    simp only [kinetic,dressed,w,z,br_add,br_add',br_smul,br_smul',Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hw : 0 ≤ T.kinetic w w := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hr.nn i j) ?_
    simp only [w,trial,br_smul,br_smul',br_kk,norm_cloud,mul_one]
    exact mul_nonneg (hn j) (hn i)
  have hz : 0 ≤ T.kinetic z z := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hr.nn i j) ?_
    unfold z halo
    rw [br_smul,br_smul']
    exact mul_nonneg (next_nn hr hn i)
      (mul_nonneg (next_nn hr hn j) (chi_positive h n _ _ p _))
  rw [he,kin_swap hr z w,ha.square]
  have hm : T.kinetic w z = I (2*p) h n * scalarNorm (T.next a) := kin_mixed h n hr p r a
  rw [hm]
  linarith [mul_nonneg (sq_nonneg t) hz]

end Net

end Fock
end Ohmic
