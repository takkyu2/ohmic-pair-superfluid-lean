module

public import Ohmic.SpinBounds
public import Ohmic.Binding

/-! A direct zero-temperature comparison and the unit Lipschitz contact bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Lattice

open Classical

open Net Flow Laplace

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Nonempty V] {J : V → V → ℝ} {p t z u v : ℝ}

omit [Nonempty V] in
theorem cross (hp : 0 ≤ p) (i j : V) : (∫ x,
    (charge (point i)) x * (charge (point j)) x ∂(medium V p).μ) = p*point i j := by
  rw [medium_integral hp ((charge (point i)).bm.mul (charge (point j)).bm)]
  have ht : (∫ x in Ioi 0, decay 0 x) = 1 := by
    change tail 0 0 = 1
    simp [tail_eq le_rfl,decay]
  simp only [charge,integral_mul_const,ht,one_mul]
  simp [point]

theorem no_binding (h : Lattice J z) (hp : 0 ≤ p) (ht : 0 ≤ t) (hu : 2*p ≤ u) :
    binding J p t u ≤ 0 := by
  refine Spin.nonbinding (b:=medium V p) (fun i => charge (point i)) h.sym ht
    (by linarith : 0 ≤ u) (fun i j _ => h.nn i j) (fun _ _ => Spin.point_nn ..) ?_
  intro i j
  rw [cross hp]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (Spin.point_nn ..)

/-- Nonperturbative comparison, with no assertion that either bottom is attained. -/
theorem binding_zero (h : Lattice J z) (p : ℝ) (ht : 0 ≤ t) : 0 ≤ binding J p t 0 := by
  exact Spin.reflection (b:=medium V p) (fun i => charge (point i)) h.sym ht

theorem binding_slope (h : Lattice J z) (p : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : u ≤ v) :
    binding J p t u - (v-u) ≤ binding J p t v ∧ binding J p t v ≤ binding J p t u := by
  exact Spin.slope (b:=medium V p) (fun i => charge (point i)) h.sym ht hu hv

theorem binding_survives (h : Lattice J z) (p : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    binding J p t 0 - u ≤ binding J p t u ∧ -u ≤ binding J p t u := by
  have hh := (h.binding_slope p ht (le_refl 0) hu).1
  rw [sub_zero] at hh
  exact ⟨hh,by linarith [h.binding_zero p ht]⟩

end Ohmic.Fock.Lattice
