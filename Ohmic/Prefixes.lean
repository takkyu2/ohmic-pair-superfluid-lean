module

public import Ohmic.Quadrature

/-! Discrete observation cells realize exactly the continuous list of pre-event prefixes and its endpoint. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {B n k : ℕ} {u : Fin k → ℝ} {t : Fin k → Stamp B n}

def older (u : Fin k → ℝ) (s : ℝ) := univ.filter (fun i => u i < s)

def before (u : Fin k → ℝ) (i : Option (Fin k)) : Finset (Fin k) :=
  i.elim univ fun j => older u (u j)

def after (u : Fin k → ℝ) (j : Fin k) := insert j (older u (u j))

def seen (t : Fin k → Stamp B n) (a : Time B n) :=
  univ.filter fun j => rank (t j) < elapsed a

theorem sorted.pre (h : sorted u t) (j) :
    seen t (Well.prior (t j)) = older u (u j) := by
  ext i
  simp only [seen,older,mem_filter,mem_univ,true_and]
  exact h.2 i j

theorem sorted.post (h : sorted u t) (j) :
    seen t (Well.later (t j)) = after u j := by
  have e : elapsed (Well.later (t j)) = rank (t j) + 1 := by
    simp [elapsed,rank,Well.later,add_assoc]
  ext i
  simp only [seen,after,older,mem_filter,mem_univ,true_and,mem_insert,e,Nat.lt_succ_iff,
    le_iff_eq_or_lt,rank_inj.eq_iff,h.1.eq_iff,h.2]

theorem sorted.cells (h : sorted u t) (a : Time B n) :
    ∃ j, seen t a = before u j := by
  let S := univ.filter fun i => elapsed a ≤ rank (t i)
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun i => rank (t i)) hs
    refine ⟨some j,?_⟩
    ext i
    simp only [seen,before,Option.elim_some,older,mem_filter,mem_univ,true_and,← h.2]
    exact ⟨fun hi => hi.trans_le (mem_filter.mp hj).2,
      fun hi => lt_of_not_ge fun he => hi.not_ge (hmin i (mem_filter.mpr ⟨mem_univ _,he⟩))⟩
  refine ⟨none,?_⟩
  ext i
  simp only [seen,before,Option.elim_none,mem_filter,mem_univ,true_and,iff_true]
  exact lt_of_not_ge fun hi => hs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

variable [NeZero B]

theorem seen_start (t : Fin k → Stamp B n) : seen t (startCell B n) = ∅ := by
  simp [seen,startCell,elapsed]

theorem seen_end (t : Fin k → Stamp B n) : seen t (endCell B n) = univ := by
  have he : elapsed (endCell B n) = B*n := by
    have hb := NeZero.pos B
    simp [elapsed,endCell,mirror,startCell,reflect,Fin.val_rev]
    nlinarith [Nat.sub_add_cancel hb]
  exact filter_true_of_mem (fun i _ => he ▸ rank_lt (t i))

theorem sorted.all_cells (h : sorted u t) (j : Option (Fin k)) :
    ∃ a, seen t a = before u j := by
  cases j with
  | none => exact ⟨_,seen_end t⟩
  | some i => exact ⟨_,h.pre i⟩

open MeasureTheory

theorem seen_ae (hu : properTimes u) (B : ℕ) [NeZero B] :
    ∀ᵐ s ∂unitTime, ∀ᶠ n in atTop, seen (ticks B n u) (observer B n s) = older u s := by
  filter_upwards [past_ae hu B] with s hs
  filter_upwards [hs] with n hn
  ext j
  simp only [seen,older,mem_filter,hn]

end Clock.Dyson

end Phase
end Ohmic
