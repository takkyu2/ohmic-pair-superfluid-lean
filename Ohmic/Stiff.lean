module

public import Ohmic.Helicity

/-! The two helicity moduli in both dimensions, with a positive lower bound on the square torus. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open QXY.Dipole

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {m : Matter} {c : Scheme m} {ρ r q : ℝ}

def stiff2 (m : Matter) (n : ℕ) (s : Bool) (i : Bool) :=
  stiffness (planeB n) (planeA n) m n s (Planar.crossing n i)

def stiff3 (m : Matter) (n : ℕ) (s : Bool) (i : Cube.Axis) :=
  stiffness (solidB n) (solidA n) m n s (seam3 n i)

theorem size3 (n : ℕ) : Fintype.card (Cube.Vertex n) = (QXY.side n)^3 := by
  simp only [Cube.Vertex,Cube.Triple,Fintype.card_prod,ZMod.card]
  ring

theorem stiff2_eq (m : Matter) (n : ℕ) (s i : Bool) :
    stiff2 m n s i = msq (planeB n) (planeA n) m s (Planar.crossing n i) := by
  have h : 0 < QXY.side n := by unfold QXY.side; omega
  rw [stiff2,stiffness,card_site,Nat.cast_pow,div_self (by positivity),one_mul]

theorem stiff3_eq (m : Matter) (n : ℕ) (s : Bool) (i : Cube.Axis) :
    stiff3 m n s i = msq (solidB n) (solidA n) m s (seam3 n i) / QXY.side n := by
  have h : 0 < QXY.side n := by unfold QXY.side; omega
  rw [stiff3,stiffness,size3,Nat.cast_pow]
  field_simp

theorem integer_bit (x : ℤ) : bit (x ≠ 0) ≤ (x:ℝ)^2 := by
  by_cases hx : x = 0
  · simp [bit,hx]
  have h : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hx; omega
  rw [bit_true hx]
  exact_mod_cast h

theorem chance_lower (H : E → Finset V) (A : E → V → ℤ) (hm : m.Proper)
    (s : Bool) (a : E → ℤ) : chance H A m s a ≤ msq H A m s a :=
  expect_mono H A hm (observable.mask _) (W_test s a).sq fun z _ => integer_bit (wind s a z)

theorem motion_eq (m : Matter) (n : ℕ) (i : Bool) :
    motion2 m n i = chance (planeB n) (planeA n) m true (Planar.crossing n i) := by
  simp only [motion2,moving,nonzeroMass,D,chance,expect,thermal,closed,wind_true,mul_assoc]

theorem stiff_plane (hc : c.works q) (n : ℕ) (i : Bool) :
    reward 8 / 6 ≤ stiff2 m n true i := by
  refine (plane_current hc n i).trans ?_
  rw [motion_eq,stiff2_eq]
  exact chance_lower _ _ hc.proper _ _

theorem upper2 (hc : c.works q) (hb : Budget c ρ r) (n : ℕ) (s i : Bool) :
    stiff2 m n s i ≤ roof c ρ r :=
  stiffness_uniform hc (plane_wires n) hb (plane_axes n) s i

theorem upper3 (hc : c.works q) (hb : Budget c ρ r) (n : ℕ) (s : Bool) (i : Cube.Axis) :
    stiff3 m n s i ≤ roof c ρ r :=
  stiffness_uniform hc (solid_wires n) hb (solid_axes n) s i

end Clock.Dyson

end Phase
end Ohmic
