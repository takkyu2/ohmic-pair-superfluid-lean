module

public import Ohmic.Cover

/-! Normalized Bose matrix elements on internal jumps and at the measurement seam. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

variable {B n : ℕ} [NeZero B] (d : Well)

def prior (u : Stamp B n) : Time B n := (u.1,u.2.castSucc)
def later (u : Stamp B n) : Time B n := (u.1,u.2.succ)

omit [NeZero B] in
theorem prior_rev (u : Stamp B n) :
    mirror B (n+1) (prior (mirror B n u)) = later u := by
  apply Prod.ext
  · exact Fin.rev_rev _
  apply Fin.ext
  simp [mirror,reflect,prior,later,Fin.val_rev]
  omega

omit [NeZero B] in
theorem later_rev (u : Stamp B n) :
    mirror B (n+1) (later (mirror B n u)) = prior u := by
  apply Prod.ext
  · exact Fin.rev_rev _
  apply Fin.ext
  simp [mirror,reflect,prior,later,Fin.val_rev]
  omega

/-- A normalized matrix element. At a unit jump the higher of the two occupation
numbers gives precisely the Bose square root, for either creation or annihilation. -/
def factor (N : Numbers B n) (s : Bool) (a z : Time B n) :=
  Real.sqrt ((max (N s a) (N s z) : ℤ) / (d.ν:ℝ))

def oneStep (N : Numbers B n) (u : Stamp B n) (z : Slot) :=
  z.elim 1 fun m => d.factor N m.1 (prior u) (later u)

def leg (N : Numbers B n) (x : Stream B n) :=
  ∏ u : Stamp B n, d.oneStep N u (x u.1 u.2)

def seam (N : Numbers B n) (s : Bool) :=
  if N s (startCell B n) = N s (endCell B n) then 1 else
    d.factor N s (startCell B n) (endCell B n)

def sourceFactor (N : Numbers B n) := d.seam N true * d.seam N false

omit [NeZero B] in
theorem factor_swap (N : Numbers B n) (s a z) : d.factor N s a z = d.factor N s z a := by
  simp only [factor,max_comm (N s a) (N s z)]

omit [NeZero B] in
theorem factor_rev (N : Numbers B n) (s a z) :
    d.factor (reverseN N) s a z = d.factor N s (mirror B (n+1) a) (mirror B (n+1) z) := rfl

omit [NeZero B] in
theorem oneStep_none (N : Numbers B n) (u : Stamp B n) : d.oneStep N u none = 1 := rfl

omit [NeZero B] in
theorem oneStep_some (N : Numbers B n) (u : Stamp B n) (m : Mark) :
    d.oneStep N u (some m) = d.factor N m.1 (prior u) (later u) := rfl

omit [NeZero B] in
theorem oneStep_rev (N : Numbers B n) (u : Stamp B n) (z : Slot) :
    d.oneStep (reverseN N) (mirror B n u) (z.map turn) = d.oneStep N u z := by
  cases z with
  | none =>
    rw [Option.map_none]
    exact (d.oneStep_none _ _).trans (d.oneStep_none N u).symm
  | some m =>
    rw [Option.map_some,oneStep_some,oneStep_some,factor_rev,prior_rev,later_rev]
    exact d.factor_swap N m.1 (later u) (prior u)

omit [NeZero B] in
theorem leg_rev (N : Numbers B n) (x : Stream B n) :
    d.leg (reverseN N) (back x) = d.leg N x := by
  rw [leg,leg,← Equiv.prod_comp (mirror B n)]
  refine prod_congr rfl fun u _ => ?_
  have he : back x (mirror B n u).1 (mirror B n u).2 = (x u.1 u.2).map turn := by
    simp [back,mirror,reflect]
  rw [he]
  exact d.oneStep_rev N u _

theorem seam_rev (N : Numbers B n) (s) :
    d.seam (reverseN N) s = d.seam N s := by
  have h : mirror B (n+1) (endCell B n) = startCell B n := mirror_twice _
  have hu : reverseN N s (startCell B n) = N s (endCell B n) := rfl
  have hz : reverseN N s (endCell B n) = N s (startCell B n) := by rw [reverseN,h]
  simp only [seam,hu,hz,factor_rev,h,← show endCell B n = mirror B (n+1) (startCell B n) from rfl,
    show N s (endCell B n) = N s (startCell B n) ↔ N s (startCell B n) = N s (endCell B n) from eq_comm,
    d.factor_swap N s (endCell B n) (startCell B n)]

theorem source_rev (N : Numbers B n) :
    d.sourceFactor (reverseN N) = d.sourceFactor N := by simp [sourceFactor,seam_rev]

end Well

end Clock

end Phase
end Ohmic
