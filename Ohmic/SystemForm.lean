module

public import Ohmic.SpinForm

/-! The exact microscopic form and the charge-preserving two-hop form as kernels. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Net

open Classical

open Split
variable {V C : Type} [Fintype V] [Fintype C] {T : Net V C} {K p t U u : ℝ}

def scalarK (T : Net V C) (u : ℝ) : Ker C := fun i j =>
  (if i = j then u*T.D i else 0) - ∑ a, T.neutral a i j

omit [Fintype V] in
theorem br_point (v : Vec C) : br point v v = scalarNorm (fun i => v i) := by
  simp [br_full,point,ite_mul,scalarNorm,sq]

theorem br_scalar (v : Vec C) :
    br (T.scalarK u) v v = T.effective u (fun i => v i) := by
  simp only [br_full,scalarK,sub_mul,Finset.sum_sub_distrib]
  rw [effective,scalarHop,scalarCost,Finset.mul_sum]
  congr 1
  · simp [ite_mul,mul_assoc,sq]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem sharp_scalar [Nonempty C] (hr : T.Regular K) (hu : 0 ≤ u) :
    Sharp point (T.scalarK u) (T.effectiveEdge u) := by
  let e : Vec C ≃ (C → ℝ) := Finsupp.equivFunOnFinite
  refine from_quotients e.symm e.symm.surjective _ _ scalarNorm (T.effective u) _
    ?_ ?_ ?_ ?_ scalarNorm_nn (effective_le hr hu) rfl
      ⟨fun _ => 1, by simp [scalarNorm,Fintype.card_pos]⟩
  · intro v; rw [br_point]; simp [e]
  · intro v; rw [br_scalar]; simp [e]
  · intro i j; simp [point,eq_comm]
  · intro i j
    by_cases h : i = j
    · rw [h]
    simp only [scalarK,ite_eq_right h,ite_eq_right (Ne.symm h),neutral_sym (T:=T) _ i j]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

abbrev Atom (V C : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) := C × Label V p

def normK : Ker (Atom V C p) :=
  fun x y => if x.1 = y.1 then innerK x.2 y.2 else 0

def microK (T : Net V C) (p t U : ℝ) : Ker (Atom V C p) := fun x y =>
  (if x.1 = y.1 then energyK (charge (T.r x.1)) x.2 y.2 + U*T.D x.1*innerK x.2 y.2
    else 0) - t*T.B x.1 y.1*innerK x.2 y.2

omit [MeasurableSingletonClass V] in
theorem br_normK (v : C → Packet V p) : br normK (pack v) (pack v) = size v := by
  exact Spin.br_normK v

theorem br_microK (v : C → Packet V p) :
    br (T.microK p t U) (pack v) (pack v) = T.energy t U v :=
  Spin.br_microK (T := T.coupled) (t := t) (U := U) v

theorem sharp_micro [Nonempty C] (hr : T.Regular K) (p : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ U) :
    Sharp normK (T.microK p t U) (T.bottom p t U) :=
  Spin.sharp_micro hr.control (medium V p) ht hu

end Ohmic.Fock.Net
