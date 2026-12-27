module

public import Ohmic.Well

/-! Parametrize all admissible number trajectories and identify the insertion at the time seam. -/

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

variable {B n : ℕ} [NeZero B] {E V : Type} [Fintype E]

abbrev Minima := ℕ × ℕ
abbrev Numbers (B n : ℕ) := Bool → Time B n → ℤ

def baseHole (m : Minima) (s : Bool) := if s then m.1 else m.2

namespace Well

variable (d : Well)

def number (g : Numbers B n) (m : Minima) : Numbers B n :=
  fun s a => (d.ν:ℤ) - holes (g s) (baseHole m s) a

def admitted (N : Numbers B n) := ∀ s a, 0 ≤ N s a ∧ N s a ≤ (d.ν:ℤ)

def innerBand (N : Numbers B n) (v : ℝ) :=
  ∀ s a, v^2 * (d.ν:ℝ) ≤ (N s a:ℝ)

def space (H : ℕ) := (range H) ×ˢ (range H)

def reverseN (N : Numbers B n) : Numbers B n := fun s a => N s (mirror B (n+1) a)

theorem number_rev (A : E → V → ℤ) (v : V) (x : E → Stream B n) (m) :
    d.number (level A v (back ∘ x)) m = reverseN (d.number (level A v x) m) := by
  funext s a
  simp only [number,reverseN,holes_rev]

omit [NeZero B] in
theorem admit_rev (N : Numbers B n) : d.admitted (reverseN N) ↔ d.admitted N := by
  constructor
  · intro h s a
    simpa only [reverseN,mirror_twice] using h s (mirror B (n+1) a)
  exact fun h s a => h s _

theorem number_top (g : Numbers B n) (m s a) :
    d.number g m s a ≤ (d.ν:ℤ) - baseHole m s :=
  sub_le_sub_left (holes_min _ _ _) _

theorem number_maximum (g : Numbers B n) (m s) :
    ∃ a, d.number g m s a = (d.ν:ℤ) - baseHole m s := by
  obtain ⟨a,ha⟩ := reaches (g s)
  exact ⟨a,by simp only [number,holes,ha,sub_self,add_zero]⟩

theorem number_diff (g : Numbers B n) (m s a z) :
    d.number g m s a - d.number g m s z = g s a - g s z := by
  simp [number,holes]

theorem closing (A : E → V → ℤ) (i : V) (x : E → Stream B n) (m s) :
    d.number (level A i x) m s (endCell B n) -
      d.number (level A i x) m s (startCell B n) = transfer A s x i := by
  rw [number_diff,level_end,level_start,sub_zero]

omit [NeZero B] in
theorem base_bound {H : ℕ} {m : Minima} (hm : m ∈ space H) (s : Bool) :
    baseHole m s < H := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm
  cases s
  · exact mem_range.mp h₂
  exact mem_range.mp h₁

end Well

end Clock

end Phase
end Ohmic
