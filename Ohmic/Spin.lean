module

public import Ohmic.Iterates

/-! A common form for signed hopping, diagonal potentials, discrete modes and continuous media. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock

open Classical Net



/-- A finite matter system with a family of real sources on one spectral measure space. -/
structure Spin (Ω C : Type) [MeasurableSpace Ω] where
  r : C → Source Ω
  B : C → C → ℝ
  D : C → ℝ

namespace Spin

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
variable (T : Spin Ω C)

def penalty (v : Family C b) := ∑ i, T.D i * br innerK (v i) (v i)
def kinetic (v w : Family C b) := ∑ i, ∑ j, T.B i j * br innerK (v i) (w j)
def fieldEnergy (v : Family C b) := ∑ i, br (energyK (T.r i)) (v i) (v i)
def energy (t U : ℝ) (v : Family C b) := T.fieldEnergy v + U * T.penalty v - t * T.kinetic v v
def quotients (b : Reservoir Ω) (t U : ℝ) : Set ℝ :=
  {x | ∃ v : Family C b, 0 < size v ∧ T.energy t U v / size v = x}
def bottom (b : Reservoir Ω) (t U : ℝ) := sInf (T.quotients b t U)

structure Control (K : ℝ) : Prop where
  sym : ∀ i j, T.B i j = T.B j i
  rows : ∀ i, ∑ j, |T.B i j| ≤ K
  cost : ∀ i, 0 ≤ T.D i

def fromNbr (v : Family C b) (i : C) := ∑ j, T.B i j • v j

theorem inhabited [Nonempty C] (b : Reservoir Ω) (t U : ℝ) : (T.quotients b t U).Nonempty := by
  refine ⟨_,fun _ => ket (vacuum _),?_,rfl⟩
  simp [size,Fintype.card_pos]

theorem bottom_ge [Nonempty C] {t U e : ℝ} (he : ∀ v : Family C b, e * size v ≤ T.energy t U v) :
    e ≤ T.bottom b t U := by
  refine le_csInf (T.inhabited ..) ?_
  rintro x ⟨v,hv,rfl⟩
  exact (le_div_iff₀ hv).mpr (he v)

def scale (B : C → C → ℝ) := ∑ i, ∑ j, |B i j|

omit [MeasurableSpace Ω] in
theorem row_scale (B : C → C → ℝ) (i : C) : ∑ j, |B i j| ≤ scale B :=
  Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem control (hs : ∀ i j, T.B i j = T.B j i) (hd : ∀ i, 0 ≤ T.D i) : T.Control (scale T.B) :=
  ⟨hs,row_scale _,hd⟩

end Spin

variable {V C : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

def Net.coupled (T : Net V C) : Spin (V × ℝ) C := ⟨fun i => charge (T.r i),T.B,T.D⟩

theorem Net.Regular.control [Fintype C] {T : Net V C} {K : ℝ} (h : T.Regular K) :
    T.coupled.Control K := by
  refine ⟨h.sym,fun i => ?_,h.cost⟩
  simpa only [coupled,abs_of_nonneg (h.nn _ _)] using h.rows i

end Ohmic.Fock
