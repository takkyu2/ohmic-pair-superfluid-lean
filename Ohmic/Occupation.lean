module

public import Ohmic.EventCurrent

/-! Occupation numbers indexed by subsets of earlier events. Admission tests only actual prefixes. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {B n k : ℕ} {E V : Type} {u : Fin k → ℝ} {t : Fin k → Stamp B n}

abbrev Counts (k : ℕ) := Bool → Finset (Fin k) → ℤ

def onCells (t : Fin k → Stamp B n) (Z : Counts k) : Numbers B n :=
  fun s a => Z s (seen t a)

def highest (u : Fin k → ℝ) (Z : Counts k) (s : Bool) :=
  univ.sup' univ_nonempty (fun j => Z s (before u j))

def occupation (d : Well) (u : Fin k → ℝ) (Z : Counts k) (m : Minima) : Counts k :=
  fun s S => (d.ν:ℤ) - ((baseHole m s:ℤ) + (highest u Z s - Z s S))

def legal (d : Well) (u : Fin k → ℝ) (N : Counts k) :=
  ∀ s j, 0 ≤ N s (before u j) ∧ N s (before u j) ≤ (d.ν:ℤ)

theorem level_path [Fintype E] [DecidableEq E] {l : Listing E k}
    (h : distinct (layout B n k E (l,t))) (A : E → V → ℤ) (v) :
    level A v (record l t) = onCells t (rise A l v) :=
  funext fun s => funext fun a => level_eq h A v s a

variable [NeZero B]

theorem sorted.peak (h : sorted u t) (Z : Counts k) (s : Bool) :
    Clock.peak (onCells t Z s) = highest u Z s := by
  refine le_antisymm (sup'_le _ _ (fun a _ => ?_)) (sup'_le _ _ (fun j _ => ?_))
  · obtain ⟨j,hj⟩ := h.cells a
    rw [onCells,hj]
    exact le_sup' (fun j => Z s (before u j)) (mem_univ j)
  obtain ⟨a,ha⟩ := h.all_cells j
  rw [← ha]
  exact le_peak (onCells t Z s) a

theorem sorted.number (h : sorted u t) (d : Well) (Z : Counts k) (m) :
    d.number (onCells t Z) m = onCells t (occupation d u Z m) := by
  funext s a
  rw [Well.number,holes,h.peak]
  rfl

theorem sorted.legal_iff (h : sorted u t) (d : Well) (N : Counts k) :
    d.admitted (onCells t N) ↔ legal d u N := by
  constructor
  · intro he s j
    obtain ⟨a,ha⟩ := h.all_cells j
    rw [← ha]
    exact he s a
  intro he s a
  obtain ⟨j,hj⟩ := h.cells a
  rw [onCells,hj]
  exact he s j

theorem occupation_diff (d : Well) (u : Fin k → ℝ) (Z : Counts k) (m s S T) :
    occupation d u Z m s S - occupation d u Z m s T = Z s S - Z s T := by
  simp [occupation]

theorem single_event {A : E → V → ℤ} (l : Listing E k) (v : V)
    (d : Well) (u : Fin k → ℝ) (m s i) :
    occupation d u (rise A l v) m s (after u i) -
      occupation d u (rise A l v) m s (older u (u i)) =
      hop s (l i).2 * A (indexOf l i) v := by
  rw [occupation_diff,after,rise,rise,sum_insert (by simp [older]),add_sub_cancel_right]

end Clock.Dyson

end Phase
end Ohmic
