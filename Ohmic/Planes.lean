module

public import Ohmic.StackBound

/-! Embed the required stack in all three orientations. The common stiffness is uniformly positive. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {n : ℕ} {m : Matter} {c : Scheme m} {q : ℝ}

def sliceVertices (i : Cube.Axis) : Coord n × Site n ≃ Cube.Vertex n :=
  match i with
  | none => Cube.turn false
  | some _ => Equiv.refl _

def sliceDir (i : Cube.Axis) : Bool := i.getD false

def sliceAxis (i : Cube.Axis) (d : Bool) : Cube.Axis :=
  match i with
  | none => if d then some true else none
  | some _ => some d

def sliceEdges (i : Cube.Axis) (j : Coord n × Bond n) : Cube.Edge n :=
  (sliceVertices i (j.1,tip j.2),sliceAxis i j.2.2)

theorem sliceEnds (i : Cube.Axis) (t : Coord n) (e : Bond n) :
    Cube.steps n (sliceEdges i (t,e)) =
      (sliceVertices i (t,e.1),sliceVertices i (t,tip e)) := by
  rcases e with ⟨⟨x,y⟩,d⟩
  cases i <;> cases d <;>
    simp [Cube.steps,sliceEdges,sliceVertices,Cube.turn,Cube.unit,sliceAxis,tip,QXY.step]

theorem sliceSeam (i : Cube.Axis) (t : Coord n) (e : Bond n) :
    seam3 n i (sliceEdges i (t,e)) = Planar.crossing n (sliceDir i) e := by
  rcases e with ⟨⟨x,y⟩,d⟩
  unfold seam3 seamAt
  rw [sliceEnds]
  rcases i with _|(_|_) <;> cases d <;>
    simp [sliceEdges,sliceVertices,Cube.turn,sliceAxis,xyz,Planar.crossing,sliceDir,coord]

def threeStack (n : ℕ) (i : Cube.Axis) : Stack (Coord n) n (Cube.steps n) (seam3 n i) where
  dir := sliceDir i
  vertices := sliceVertices i
  edges := sliceEdges i
  inj := by
    rintro ⟨t,e⟩ ⟨u,f⟩ h
    have he := congrArg (Cube.steps n) h
    rw [sliceEnds,sliceEnds] at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨rfl,h₀⟩ := Prod.mk.inj ((sliceVertices _).injective h₁)
    have ht := (Prod.mk.inj ((sliceVertices _).injective h₂)).2
    exact Prod.ext rfl (ordered_bond h₀ ht)
  ends := sliceEnds i
  seam := sliceSeam i

def twoStack (n : ℕ) (i : Bool) : Stack Unit n (Planar.steps n) (Planar.crossing n i) where
  dir := i
  vertices :=
    { toFun := Prod.snd
      invFun := fun x => ((),x)
      left_inv := fun x => by cases x; rfl
      right_inv := fun _ => rfl }
  edges := Prod.snd
  inj := fun _ _ h => Prod.ext (Subsingleton.elim _ _) h
  ends := fun _ _ => rfl
  seam := fun _ _ => rfl

theorem common2 (hc : c.works q) (n : ℕ) (i : Bool) : floorTwist ≤ stiff2 m n true i := by
  rw [stiff2_eq]
  simpa only [Fintype.card_unit,Nat.cast_one,one_mul,planeA] using
    (twoStack n i).lower hc (plane_wires n)

theorem common3 (hc : c.works q) (n : ℕ) (i : Cube.Axis) : floorTwist ≤ stiff3 m n true i := by
  have h : 0 < QXY.side n := by unfold QXY.side; omega
  rw [stiff3_eq,le_div_iff₀ (by positivity),mul_comm]
  simpa only [ZMod.card,solidA] using (threeStack n i).lower hc (solid_wires n)

end Clock.Dyson

end Phase
end Ohmic
