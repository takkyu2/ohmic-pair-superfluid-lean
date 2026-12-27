module

public import Ohmic.Machine
public import Ohmic.Spatial

/-! Bosonic number paths parametrized by their minimum number of holes. -/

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

variable {B n : ℕ} {E V : Type} [Fintype E] {A : E → V → ℤ}

/-- The number of particles added to site v along the trajectory, including its sign. -/
def transfer (A : E → V → ℤ) (s : Bool) (x : E → Stream B n) : V → ℤ :=
  net A (flux s ∘ x)

def level (A : E → V → ℤ) (v : V) (x : E → Stream B n) (s : Bool) :=
  path A (amps s) v x

theorem transfer_rev (A : E → V → ℤ) (s) (x : E → Stream B n) :
    transfer A s (back ∘ x) = - transfer A s x := by
  ext v
  simp [transfer,net,reverse_flux]

theorem level_rev (A : E → V → ℤ) (v : V) (x : E → Stream B n) (s) (a : Time B n) :
    level A v (back ∘ x) s a = level A v x s (mirror B (n+1) a) - transfer A s x v := by
  simp only [level,path,transfer,net,Function.comp_apply,reverse_amps,sub_mul,sum_sub_distrib]

variable [NeZero B]

def startCell (B n : ℕ) [NeZero B] : Time B n := (0,0)
def endCell (B n : ℕ) [NeZero B] := mirror B (n+1) (startCell B n)

omit [NeZero B] in
theorem mirror_twice (a : Time B n) : mirror B (n+1) (mirror B (n+1) a) = a := by
  simp [mirror,reflect,Prod.map]

theorem level_start (A : E → V → ℤ) (v : V) (x : E → Stream B n) (s) :
    level A v x s (startCell B n) = 0 := by
  simp [level,path,amps,cursor_flat,elapsed,startCell]

theorem level_end (A : E → V → ℤ) (v : V) (x : E → Stream B n) (s) :
    level A v x s (endCell B n) = transfer A s x v := by
  exact sub_eq_zero.mp ((level_rev A v x s (startCell B n)).symm.trans (level_start ..))

def peak (g : Time B n → ℤ) := univ.sup' univ_nonempty g

theorem reaches (g : Time B n → ℤ) : ∃ a, g a = peak g := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty g
  exact ⟨a,ha.symm⟩

theorem le_peak (g : Time B n → ℤ) (a : Time B n) : g a ≤ peak g :=
  le_sup' g (mem_univ a)

theorem peak_rev (A : E → V → ℤ) (v : V) (x : E → Stream B n) (s) :
    peak (level A v (back ∘ x) s) = peak (level A v x s) - transfer A s x v := by
  obtain ⟨a,ha⟩ := reaches (level A v (back ∘ x) s)
  obtain ⟨z,hz⟩ := reaches (level A v x s)
  refine le_antisymm ?_ ?_
  · rw [← ha,level_rev]
    exact sub_le_sub (le_peak _ _) le_rfl
  have hh := le_peak (level A v (back ∘ x) s) (mirror B (n+1) z)
  rwa [level_rev,mirror_twice,hz] at hh

/-- m is the number of holes at the highest point of the trajectory. -/
def holes (g : Time B n → ℤ) (m : ℕ) (a : Time B n) := (m:ℤ) + (peak g - g a)

theorem holes_min (g : Time B n → ℤ) (m : ℕ) (a : Time B n) : (m:ℤ) ≤ holes g m a :=
  le_add_of_nonneg_right (sub_nonneg.mpr (le_peak g _))

theorem holes_rev (A : E → V → ℤ) (v : V) (x : E → Stream B n) (s) (m) (a) :
    holes (level A v (back ∘ x) s) m a =
      holes (level A v x s) m (mirror B (n+1) a) := by
  rw [holes,holes,peak_rev,level_rev,sub_sub_sub_cancel_right]

theorem holes_inc (g : Time B n → ℤ) (m : ℕ) (a z : Time B n) :
    holes g m a - holes g m z = g z - g a := by unfold holes; ring

end Clock

end Phase
end Ohmic
