module

public import Ohmic.Occupation

/-! Exact reduction of the seam and all Bose hopping elements to finite products over events. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {B n k : ℕ} {E : Type} {u : Fin k → ℝ} {t : Fin k → Stamp B n}

def root (d : Well) (N : Counts k) (s : Bool) (S T : Finset (Fin k)) :=
  Real.sqrt ((max (N s S) (N s T) : ℤ) / (d.ν:ℝ))

def closure (d : Well) (N : Counts k) (s : Bool) :=
  if N s ∅ = N s univ then 1 else root d N s ∅ univ

def ends (d : Well) (N : Counts k) := closure d N true * closure d N false

def elements [DecidableEq E] (d : Well) (u : Fin k → ℝ) (l : Listing E k) (S : Finset E)
    (N : Counts k) :=
  ∏ i, if indexOf l i ∈ S then root d N (l i).2.1 (older u (u i)) (after u i) else 1

theorem factor_cells (d : Well) (N : Counts k) (t : Fin k → Stamp B n) (s a b) :
    d.factor (onCells t N) s a b = root d N s (seen t a) (seen t b) := rfl

theorem source_cells [NeZero B] (d : Well) (N : Counts k) (t : Fin k → Stamp B n) :
    d.sourceFactor (onCells t N) = ends d N := by
  simp only [Well.sourceFactor,ends,Well.seam,closure,factor_cells,onCells,seen_start,seen_end]

variable [Fintype E] [DecidableEq E]

theorem sorted.elements (h : sorted u t) (d : Well) (N : Counts k) (l : Listing E k)
    (S : Finset E) :
    d.internal S (record l t) (onCells t N) = Dyson.elements d u l S N := by
  let f (p : Position E B n) (z : Slot) :=
    if p.1 ∈ S then d.oneStep (onCells t N) p.2 z else 1
  have he := prod_assign (h.layout l) f (by simp [f,Well.oneStep])
  rw [Fintype.prod_prod_type] at he
  refine Eq.trans ?_ (he.trans ?_)
  · have hS : S = univ.filter fun e => e ∈ S := by ext; simp
    rw [Well.internal,hS,prod_filter]
    refine prod_congr rfl fun e _ => ?_
    by_cases h' : e ∈ S
    · simp only [f,h',ite_true]
      rfl
    simp [f,h']
  refine prod_congr rfl fun i _ => ?_
  change (if indexOf l i ∈ S then
    d.factor (onCells t N) (l i).2.1 (Well.prior (t i)) (Well.later (t i)) else 1) = _
  rw [factor_cells,h.pre,h.post]

end Clock.Dyson

end Phase
end Ohmic
