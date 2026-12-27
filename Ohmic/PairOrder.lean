module

public import Ohmic.Axes

/-! Volume-independent microscopic pair lower bounds in two and three dimensions. -/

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

variable {m : Matter} {c : Scheme m} {q : ℝ} {n : ℕ}

def pair3 (m : Matter) (x y : Cube.Vertex n) :=
  pair (solidB n) (solidA n) m (dip x y)

def pair2 (m : Matter) (x y : Site n) :=
  pair (planeB n) (planeA n) m (dip x y)

def lowerCurve (r : ℕ) :=
  reward 192 / 4 * (1+(r:ℝ))^(-(384*softness):ℝ)

def motion2 (m : Matter) (n : ℕ) (i : Bool) :=
  moving (planeB n) (planeA n) m (Planar.crossing n i) / Z (planeB n) (planeA n) m

theorem lowerCurve_pos (r : ℕ) : 0 < lowerCurve r := by
  have := reward_pos 192
  unfold lowerCurve
  positivity

theorem solid_order (hc : c.works q) (x y : Cube.Vertex n) : 1/2 ≤ pair3 m x y := by
  refine le_trans ?_ (compare_pair hc (solid_wires n) (dip x y))
  rw [le_div_iff₀ (partition_pos c.s.wt (c.s.heavy _) (solidA n)),mul_comm]
  exact Cube.lower c.s x y

theorem plane_order (hc : c.works q) {x : Site n} (hx : x ≠ 0) :
    lowerCurve (R x) ≤ pair2 m 0 x := by
  refine le_trans ?_ (compare_pair hc (plane_wires n) (dip 0 x))
  rw [le_div_iff₀ (partition_pos c.s.wt (c.s.heavy _) (planeA n))]
  exact Planar.plane_lower c.s.good x hx

theorem plane_current (hc : c.works q) (n : ℕ) (i : Bool) :
    reward 8 / 6 ≤ motion2 m n i := by
  refine le_trans ?_ (compare_motion hc (plane_wires n) (Planar.crossing n i))
  rw [le_div_iff₀ (partition_pos c.s.wt (c.s.heavy _) (planeA n))]
  exact Planar.seam_lower c.s.good n i

theorem ordered_gas :
    ∃ m : Matter, m.Proper ∧
      (∀ n (x y : Cube.Vertex n), 1/2 ≤ pair3 m x y) ∧
      (∀ n (x : Site n), x ≠ 0 → lowerCurve (R x) ≤ pair2 m 0 x) ∧
      (∀ n i, reward 8 / 6 ≤ motion2 m n i) := by
  obtain ⟨m,c,hc⟩ := Scheme.choose_scheme zero_lt_one
  exact ⟨m,hc.proper,fun _ => solid_order hc,fun _ _ hx => plane_order hc hx,plane_current hc⟩

end Clock.Dyson

end Phase
end Ohmic
