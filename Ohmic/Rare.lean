module

public import Ohmic.SeamPosition

/-! Application to both box geometries, in all axial directions and for both species. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {n : ℕ} {m : Matter} {c : Scheme m}

def single2 (m : Matter) (s : Bool) (x y : Site n) :=
  single (planeB n) (planeA n) m s (dip x y)

def single3 (m : Matter) (s : Bool) (x y : Cube.Vertex n) :=
  single (solidB n) (solidA n) m s (dip x y)

def seam3 (n : ℕ) (i : Cube.Axis) :=
  seamAt (Cube.steps n) Prod.snd xyz i

def relativeChance {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (a : E → ℤ) :=
  expect H A m (fun z => bit (opposite a z ≠ 0))

theorem decay2 (hc : c.works rarity) (s : Bool) (x y : Site n) :
    single2 m s x y ≤ (1/2:ℝ) ^ distance coord x y :=
  single_decay hc (plane_wires n) s ((plane_axes n).hop x) (by rw [distance_self,zero_add])

theorem decay3 (hc : c.works rarity) (s : Bool) (x y : Cube.Vertex n) :
    single3 m s x y ≤ (1/2:ℝ) ^ distance xyz x y :=
  single_decay hc (solid_wires n) s ((solid_axes n).hop x) (by rw [distance_self,zero_add])

theorem seam2_eq (n : ℕ) (i : Bool) :
    seamAt (Planar.steps n) Prod.snd coord i = Planar.crossing n i := rfl

theorem rare2 (hc : c.works rarity) (n : ℕ) (i : Bool) :
    relativeChance (planeB n) (planeA n) m (Planar.crossing n i) ≤
      (Fintype.card (Site n):ℝ)*(1/2:ℝ)^(n+3) :=
  winding_rare hc (plane_wires n) ((plane_axes n).no_cross i) ((plane_axes n).cross i)

theorem rare3 (hc : c.works rarity) (n : ℕ) (i : Cube.Axis) :
    relativeChance (solidB n) (solidA n) m (seam3 n i) ≤
      (Fintype.card (Cube.Vertex n):ℝ)*(1/2:ℝ)^(n+3) :=
  winding_rare hc (solid_wires n) ((solid_axes n).no_cross i) ((solid_axes n).cross i)

end Clock.Dyson

end Phase
end Ohmic
