module

public import Ohmic.Scalars
public import Ohmic.Local
public import Ohmic.Resolvent

/-! Configuration-space adjacency and the full variational problem. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

open scoped MatrixOrder in
theorem decompose {X : Type} {K : Ker X} (h : PSD K) (v : C → Vec X) :
    ∃ a : C → C → ℝ, ∀ i j, br K (v i) (v j) = ∑ l, a l i * a l j := by
  let A := Matrix.of fun i j => br K (v i) (v j)
  have hp : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      simp [A,h.swap (v j) (v i)]
    · intro x
      have ha := h.nn (∑ i, x i • v i)
      rw [br_sum] at ha
      simp only [br_smul,br_sum',br_smul'] at ha
      simpa [A,Matrix.mulVec,dotProduct,mul_comm,Finset.mul_sum,mul_left_comm,mul_assoc] using ha
  have he : (CFC.sqrt A).conjTranspose * CFC.sqrt A = A := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq, CFC.sqrt_mul_sqrt_self A hp.nonneg]
  refine ⟨fun l i => (CFC.sqrt A : Matrix C C ℝ) l i,fun i j => ?_⟩
  change A i j = _
  simpa [Matrix.mul_apply] using congrArg (fun M : Matrix C C ℝ => M i j) he.symm

/-- Configuration basis C, physical sites V. The static coefficient is supplied separately. -/
structure Net (V C : Type) where
  r : C → V → ℝ
  B : C → C → ℝ
  D : C → ℝ

namespace Net
variable (T : Net V C)

structure Regular (K : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ T.B i j
  sym : ∀ i j, T.B i j = T.B j i
  rows : ∀ i, ∑ j, T.B i j ≤ K
  edge : ∀ i j, T.B i j ≠ 0 → link (T.r i) (T.r j) (T.r j) = 2
  cost : ∀ i, 0 ≤ T.D i

def block (i j : C) := if T.r i = T.r j then (1:ℝ) else 0

def neutral (i j k : C) := T.B i j * T.B i k * T.block j k

def off (i j k : C) := T.B i j * T.B i k * (1 - T.block j k)

def count (j : C) := ∑ i, ∑ k, T.neutral i j k

def other (j : C) := ∑ i, ∑ k, T.off i j k

def scalarNorm (a : C → ℝ) := ∑ j, a j ^ 2

def scalarCost (a : C → ℝ) := ∑ j, T.D j * a j ^ 2

def scalarHop (a : C → ℝ) :=
  ∑ i, ∑ j, ∑ k, T.neutral i j k * (a j * a k)

/-- The dimensionless second-order energy, with coefficient u = U_ad/A. -/
def effective (u : ℝ) (a : C → ℝ) := u*T.scalarCost a - T.scalarHop a

def A (p h : ℝ) := h^2/(2*p-1)

variable [MeasurableSpace V] {p : ℝ}

def size {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω} (v : C → Vec (Cloud b)) := ∑ i, br innerK (v i) (v i)

def penalty (v : C → Packet V p) := ∑ i, T.D i * br innerK (v i) (v i)

def kinetic (v w : C → Packet V p) :=
  ∑ i, ∑ j, T.B i j * br innerK (v i) (w j)

def back (v : C → Packet V p) :=
  ∑ i, ∑ j, ∑ k, T.neutral i j k * br innerK (v j) (v k)

def fromNbr (v : C → Packet V p) (i : C) := ∑ j, T.B i j • v j

variable [MeasurableSingletonClass V]

def fieldEnergy (v : C → Packet V p) :=
  ∑ i, br (energyK (charge (T.r i))) (v i) (v i)

def energy (h U : ℝ) (v : C → Packet V p) :=
  T.fieldEnergy v + U * T.penalty v - h * T.kinetic v v

def quotients (p h U : ℝ) : Set ℝ :=
  {x | ∃ v : C → Packet V p, 0 < size v ∧ T.energy h U v / size v = x}

def bottom (p h U : ℝ) := sInf (T.quotients p h U)

def trial (a : C → ℝ) (p : ℝ) : C → Packet V p := fun i => a i • ket (vacuum _)

theorem size_nn {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω} (v : C → Vec (Cloud b)) : 0 ≤ size v :=
  Finset.sum_nonneg fun _ _ => (psd_inner _).nn _

omit [MeasurableSingletonClass V] in
theorem trial_norm (a : C → ℝ) : size (trial a p (V := V)) = scalarNorm a := by
  simp [size,trial,scalarNorm,sq]

theorem quotients_inhabited [Nonempty C] (p h U : ℝ) : (T.quotients p h U).Nonempty := by
  let v : C → Packet V p := trial (fun _ => 1) p
  exact ⟨_,v,by simp [v,trial_norm,scalarNorm,Fintype.card_pos],rfl⟩

theorem bottom_ge [Nonempty C] {h U e : ℝ}
    (he : ∀ v : C → Packet V p, e * size v ≤ T.energy h U v) : e ≤ T.bottom p h U := by
  refine le_csInf (T.quotients_inhabited ..) ?_
  rintro x ⟨v,hv,rfl⟩
  exact (le_div_iff₀ hv).mpr (he v)

theorem bottom_le {h U : ℝ} (hl : BddBelow (T.quotients p h U))
    {v : C → Packet V p} (hv : 0 < size v) :
    T.bottom p h U * size v ≤ T.energy h U v := by
  apply (le_div_iff₀ hv).mp
  exact csInf_le hl ⟨v,hv,rfl⟩

end Net

end Fock
end Ohmic
