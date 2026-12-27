module

public import Ohmic.SpinKinetic
public import Ohmic.ArrayCore
public import Ohmic.RegionSplit

/-! The coherent Rayleigh quotient and its kernel on site-labelled configurations. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Spin

open Classical Net

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
    {T : Spin Ω C} {K t U : ℝ}

open Split

abbrev Atom (C : Type) (b : Reservoir Ω) := C × Cloud b

def normK : Ker (Atom C b) :=
  fun x y => if x.1 = y.1 then innerK x.2 y.2 else 0

def microK (T : Spin Ω C) (b : Reservoir Ω) (t U : ℝ) : Ker (Atom C b) := fun x y =>
  (if x.1 = y.1 then energyK (T.r x.1) x.2 y.2 + U*T.D x.1*innerK x.2 y.2
    else 0) - t*T.B x.1 y.1*innerK x.2 y.2

theorem br_normK (v : Family C b) : br normK (pack v) (pack v) = size v := by
  rw [br_pack,size]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [normK]
  · intro j _ hj; simp [normK,hj.symm,br]
  · simp

theorem br_microK (v : Family C b) :
    br (T.microK b t U) (pack v) (pack v) = T.energy t U v := by
  simp only [br_pack,microK,br_minus,br_mul,Finset.sum_sub_distrib,energy,
    fieldEnergy,penalty,kinetic,Finset.mul_sum,← Finset.sum_add_distrib,mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [br_plus,br_mul]
  · intro j _ hj; simp [hj.symm,br]
  · simp

theorem sharp_micro [Nonempty C] (hr : T.Control K) (b : Reservoir Ω) (ht : 0 ≤ t) (hu : 0 ≤ U) :
    Sharp normK (T.microK b t U) (T.bottom b t U) := by
  refine from_quotients pack pack_surj _ _ size (T.energy t U) _
    br_normK br_microK ?_ ?_ size_nn ?_ rfl
    ⟨fun _ => ket (vacuum _),by simp [size,Fintype.card_pos]⟩
  · rintro ⟨i,f⟩ ⟨j,g⟩
    simp [normK,eq_comm,(psd_inner _).symm f g]
  · rintro ⟨i,f⟩ ⟨j,g⟩
    by_cases h : i = j
    · subst j
      simp [microK,(psd_inner _).symm f g,(psd_energy _ _).symm f g]
    simp [microK,h,(Ne.symm h),hr.sym i j,(psd_inner _).symm f g]
  exact hr.estimate ht hu

end Ohmic.Fock.Spin
