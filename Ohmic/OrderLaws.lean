module

public import Ohmic.Scalars
public import Ohmic.SpatialMean

/-! Microscopic observables for a common set of parameters in the two dimensions. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def singleWell (m : Matter) : Prop :=
  m.Proper ∧ 0 < m.hopping ∧ 0 < m.alpha ∧ 2*m.alpha*m.w = m.C^2 ∧
  m.d.U < 4*m.alpha*m.w ∧
  (∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → 0 < m.d.γ*(i^2+j^2)+m.d.U*i*j) ∧
  (∀ i j : ℝ, m.d.shape (i+1) (j+1) + m.d.shape i j -
      m.d.shape (i+1) j - m.d.shape i (j+1) = m.d.U) ∧
  ∀ i j : ℕ, i+1 ≠ m.d.ν ∨ j+1 ≠ m.d.ν →
    m.d.shape ((m.d.ν:ℝ)-1) ((m.d.ν:ℝ)-1) < m.d.shape i j

def twistLaw (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (n : ℕ) (a : E → ℤ) : Prop :=
  0 < Z H A m ∧ ∀ s : Bool,
    (∀ t : ℝ, twistedSum H A m s a t = (fieldZ H A m s a t : ℂ)) ∧
    fieldZ H A m s a 0 = Z H A m ∧ (∀ᶠ t in 𝓝 0, 0 < fieldZ H A m s a t) ∧
    HasDerivAt (free H A m s a) 0 0 ∧
    HasDerivAt (deriv (free H A m s a)) (msq H A m s a) 0 ∧
    stiffness H A m n s a =
      (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * deriv (deriv (free H A m s a)) 0

def flowLaw (H : E → Finset V) (A : E → V → ℤ) (m : Matter)
    (n d : ℕ) (a : E → ℤ) (b C : ℝ) : Prop :=
  twistLaw H A m n a ∧
  stiffness H A m n true a ∈ Set.Icc b C ∧
  stiffness H A m n false a ∈ Set.Icc 0 (C*Real.sqrt (rateBox d n)) ∧
  stiffness H A m n false a ≤ C ∧ chance H A m false a ∈ Set.Icc 0 (rateBox d n)

/-- The source at equal endpoints is cancelled. Only off-diagonal correlators are physical here. -/
def ordered (m : Matter) (a η r b C : ℝ) : Prop :=
  singleWell m ∧
  (∀ n (x y : Site n), x ≠ y →
    pair2 m x y ∈ Set.Icc (a*(1+(R (y-x):ℝ))^(-η)) ((1+(R (y-x):ℝ))^(-r)) ∧
    ∀ s, single2 m s x y ∈ Set.Icc 0 ((1/2:ℝ)^distance coord x y)) ∧
  (∀ n (x y : Cube.Vertex n), x ≠ y →
    1/2 ≤ pair3 m x y ∧ ∀ s, single3 m s x y ∈ Set.Icc 0 ((1/2:ℝ)^distance xyz x y)) ∧
  (∀ x : ∀ n, Site n, Tendsto (fun n => offMean (pair2 m) (x n)) atTop (𝓝 0)) ∧
  (∀ n (x : Cube.Vertex n), ((QXY.side n:ℝ)^3-1)/(2*(QXY.side n:ℝ)^3) ≤
    offMean (pair3 m) x) ∧
  (∀ n i, flowLaw (planeB n) (planeA n) m n 2 (Planar.crossing n i) b C) ∧
  (∀ n i, flowLaw (solidB n) (solidA n) m n 3 (seam3 n i) b C) ∧
  (∀ i : ℕ → Bool, Tendsto (fun n => stiff2 m n false (i n)) atTop (𝓝 0)) ∧
  (∀ i : ℕ → Cube.Axis, Tendsto (fun n => stiff3 m n false (i n)) atTop (𝓝 0))

theorem twist_law (H : E → Finset V) (A : E → V → ℤ) {m : Matter} (hm : m.Proper)
    (n : ℕ) (a : E → ℤ) : twistLaw H A m n a := by
  refine ⟨Z_pos H A hm,fun s => ⟨peierls_trace H A hm s a,?_⟩⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := free_seam H A hm s a
  exact ⟨h₁,h₂,h₃,h₄,stiffness_curvature H A hm n s a⟩

end Clock.Dyson

end Phase
end Ohmic
