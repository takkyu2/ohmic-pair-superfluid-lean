module

public import Ohmic.Flatness

/-! The periodic square and cubic boxes with their original edge conventions. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {n : ℕ}

def planeB (n : ℕ) := corners (Planar.steps n)
def planeA (n : ℕ) := flowCharge (Planar.steps n)
def solidB (n : ℕ) := corners (Cube.steps n)
def solidA (n : ℕ) := flowCharge (Cube.steps n)

def xyz (i : Cube.Axis) (v : Cube.Vertex n) : Coord n :=
  i.elim v.1 (fun s => if s then v.2.2 else v.2.1)

theorem plane_axes (n : ℕ) : Axes n (Planar.steps n) Prod.snd coord := by
  refine ⟨fun _ _ he => he,?_,?_⟩
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    change (p+QXY.step i,i) = (q+QXY.step j,j) at he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    exact Prod.ext (add_right_cancel he) rfl
  rintro i ⟨p,j⟩
  cases i <;> cases j <;> simp [coord,Planar.steps,tip,QXY.step]

theorem solid_axes (n : ℕ) : Axes n (Cube.steps n) Prod.snd xyz := by
  refine ⟨?_,fun _ _ he => he,?_⟩
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    change (p-Cube.unit i,i) = (q-Cube.unit j,j) at he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    exact Prod.ext (sub_left_inj.mp he) rfl
  rintro i ⟨p,j⟩
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp [xyz,Cube.steps,Cube.unit]

theorem plane_wires (n : ℕ) : Wires (planeB n) (planeA n) :=
  (plane_axes n).wires (by decide)

theorem solid_wires (n : ℕ) : Wires (solidB n) (solidA n) :=
  (solid_axes n).wires (by decide)

end Clock.Dyson

end Phase
end Ohmic
