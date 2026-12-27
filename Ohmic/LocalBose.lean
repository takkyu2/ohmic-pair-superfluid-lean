module

public import Ohmic.WellBounds
public import Ohmic.BoseBand

/-! The physical on-site matrix element including the endpoint insertion and compensated bath. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

namespace Well

variable {E V : Type} [Fintype E] [DecidableEq V] {B n : ℕ} [NeZero B]
    (d : Well) (H : E → Finset V) (A : E → V → ℤ)

def internal (s : Finset E) (x : E → Stream B n) (N : Numbers B n) :=
  ∏ e ∈ s, d.leg N (x e)

def localWeight (s : Finset E) (x : E → Stream B n) (N : Numbers B n) :=
  if d.admitted N then d.diagonal N * d.sourceFactor N * d.internal s x N else 0

def siteSum (s : Finset E) (x : E → Stream B n) (g : Numbers B n) :=
  (∑ m ∈ space (d.ν+1), d.localWeight s x (d.number g m)) / denom d.γ ^ 2

/-- Outside the transfer sectors measured in this formalization, extend the number factor by one.
For the partition function, the two-point functions, and the windings only the first case occurs. -/
def particles (i : V) (x : E → Stream B n) :=
  if moderate A i x then d.siteSum (Thin.incident H i) x (level A i x) else 1

def physical (w C : ℝ) (i : V) (x : E → Stream B n) :=
  d.particles H A i x * bath A w C (instant B n) i x

omit [Fintype E] in
theorem localWeight_rev (s : Finset E) (x : E → Stream B n) (N : Numbers B n) :
    d.localWeight s (back ∘ x) (reverseN N) = d.localWeight s x N := by
  simp only [localWeight,admit_rev,diagonal_rev,source_rev,internal,Function.comp_apply,leg_rev]

theorem particles_rev (i : V) (x : E → Stream B n) :
    d.particles H A i (back ∘ x) = d.particles H A i x := by
  simp only [particles,moderate_rev,siteSum,number_rev,localWeight_rev]

theorem physical_rev (w C : ℝ) (i : V) (x : E → Stream B n) :
    d.physical H A w C i (back ∘ x) = d.physical H A w C i x := by
  rw [physical,physical,particles_rev,bath_rev (NeZero.pos B)]

variable [DecidableEq E] {H A}

omit [NeZero B] [DecidableEq E] in
theorem uses_transfer (ha : Linked H A) (i : V) (s : Bool) :
    Uses (Thin.incident H i) (fun x : E → Stream B n => transfer A s x i) := by
  intro x y hxy
  simp only [transfer,net,Function.comp_apply,incident_sum ha]
  exact sum_congr rfl fun e he => by rw [hxy e he]

omit [DecidableEq E] in
theorem uses_particles (ha : Linked H A) (i : V) :
    Uses (Thin.incident H i) (d.particles (n:=n) (B:=B) H A i) := by
  intro x y hxy
  have h₁ : level A i x = level A i y := funext fun s => uses_path ha i (amps s) x y hxy
  have h₂ (s) : transfer A s x i = transfer A s y i := uses_transfer ha i s x y hxy
  have h₃ (N) : d.internal (Thin.incident H i) x N = d.internal (Thin.incident H i) y N :=
    prod_congr rfl fun e he => by rw [hxy e he]
  have he : moderate A i x ↔ moderate A i y := by simp only [moderate,h₂]
  simp only [particles,he,siteSum,h₁,localWeight,h₃]

omit [DecidableEq E] in
theorem uses_physical (ha : Linked H A) (w C : ℝ) (i : V) :
    Uses (Thin.incident H i) (d.physical (n:=n) (B:=B) H A w C i) := by
  intro x y hxy
  rw [physical,physical,d.uses_particles ha i x y hxy,uses_bath ha w C _ i x y hxy]

end Well

end Clock

end Phase
end Ohmic
