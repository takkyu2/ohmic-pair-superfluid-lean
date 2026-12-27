module

public import Ohmic.Return
public import Ohmic.Grid

/-! Finite packet approximations to the virtual excursion. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p : ℝ}

namespace Return

def clock (h : NNReal) (i : ℕ) : NNReal := ⟨tick h i,tick_nn h.2 i⟩

def chi (p : ℝ) (h : NNReal) (n : ℕ) (r u : V → ℝ) : Packet V p :=
  (h:ℝ) • ∑ i ∈ Finset.range n, psi r u p (clock h i)

variable (h : NNReal) (n : ℕ) (r u : V → ℝ)

theorem vac_chi (p : ℝ) :
    br innerK (ket (vacuum _)) (chi p h n r u) = I (2*p) h n := by
  rw [chi,br_smul',br_sum']
  exact congrArg (fun t => (h:ℝ) * t) (Finset.sum_congr rfl
    (fun i _ => vac_psi r u p (clock h i)))

theorem chi_inner (hp : 0 ≤ p) (hr : link r u u = 2) :
    br innerK (chi p h n r u) (chi p h n r u) = J (2*p) h n := by
  rw [chi,br_smul,br_sum]
  simp only [br_smul',br_sum']
  unfold J rect
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun k _ => psi_inner r u hp hr (clock h i) (clock h k)

theorem chi_positive (p : ℝ) (v : V → ℝ) :
    0 ≤ br innerK (chi p h n r u) (chi p h n v u) := by
  rw [chi,chi,br_smul,br_sum]
  simp only [br_smul',br_sum',psi, br_smul,br_kk]
  unfold amp innerK
  positivity

theorem chi_energy (hp : 0 < p) (hr : link r u u = 2) :
    br (energyK (src r u)) (chi p h n r u) (chi p h n r u) ≤ I (2*p) h n := by
  rw [chi,br_smul,br_sum]
  simp only [br_smul',br_sum']
  refine le_trans (le_of_eq ?_) (rect_mono h.2 n (g := weight (2*p)) (f := fun x => rect h n (fun y =>
    2*p*weight (2*p+1) (x+y))) (fun x hx => slope_le (by positivity) h.2 n hx))
  unfold rect
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun k _ => psi_energy r u hp.le hr (clock h i) (clock h k)

end Return

namespace Net

open Return

variable {C : Type} [Fintype C] (T : Net V C)

def next (a : C → ℝ) (i : C) := ∑ j, T.B i j * a j

def BlockVector (r : V → ℝ) (a : C → ℝ) : Prop :=
  ∀ i, a i ≠ 0 → T.r i = r

def halo (u : V → ℝ) (a : C → ℝ) (p : ℝ) (h : NNReal) (n : ℕ) :=
  fun i => T.next a i • chi p h n (T.r i) u

def dressed (u : V → ℝ) (a : C → ℝ) (p t : ℝ) (h : NNReal) (n : ℕ) :=
  fun i => trial (V := V) a p i + t • T.halo u a p h n i

variable {T} {a : C → ℝ} {u : V → ℝ} {K : ℝ}

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem next_nn (hr : T.Regular K) (ha : ∀ i, 0 ≤ a i) (i : C) : 0 ≤ T.next a i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr.nn i j) (ha j)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem BlockVector.neighbor (ha : T.BlockVector u a) (hr : T.Regular K) {i : C}
    (hi : T.next a i ≠ 0) : link (T.r i) u u = 2 := by
  obtain ⟨j,-,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have he := hr.edge i j (left_ne_zero_of_mul hj)
  rwa [ha j (right_ne_zero_of_mul hj)] at he

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem BlockVector.disjoint (ha : T.BlockVector u a) (hr : T.Regular K) (i : C) :
    a i = 0 ∨ T.next a i = 0 := by
  by_contra! h
  have he := ha.neighbor hr h.2
  rw [ha i h.1] at he
  simp [link] at he

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem BlockVector.square (ha : T.BlockVector u a) :
    T.scalarHop a = scalarNorm (T.next a) := by
  unfold scalarHop scalarNorm next
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : a j = 0
  · simp [hj]
  by_cases hk : a k = 0
  · simp [hk]
  rw [neutral,block,ha j hj,ha k hk,ite_eq_left rfl]
  ring

end Net

end Fock
end Ohmic
