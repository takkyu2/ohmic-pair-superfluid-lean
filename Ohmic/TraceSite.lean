module

public import Ohmic.Retarded

/-! Convergence of the on-site Fock sum, including both endpoint insertions. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory

variable {B n k : ℕ} [NeZero B] {E V : Type} {u : Fin k → ℝ}

def potential (d : Well) (u : Fin k → ℝ) (N : Counts k) :=
  Real.exp (-(∫ s, d.shape (N true (older u s)) (N false (older u s)) ∂unitTime))

theorem potential_converges (hu : properTimes u) (d : Well) (B : ℕ) [NeZero B] (N : Counts k) :
    Tendsto (fun n => d.diagonal (onCells (ticks B n u) N)) atTop (𝓝 (potential d u N)) := by
  let f (S : Finset (Fin k)) := d.shape (N true S) (N false S)
  obtain ⟨R,hR⟩ := finite_abs f
  refine Tendsto.rexp (Tendsto.neg (avg_converges (R:=R) (B:=B)
    (a:=fun n a => f (seen (ticks B n u) a)) (fun n i => hR _) ?_))
  filter_upwards [seen_ae hu B] with s hs
  exact tendsto_const_nhds.congr' (hs.mono fun _ he => congrArg f he.symm)

variable [DecidableEq E]

def contribution (d : Well) (u : Fin k → ℝ) (l : Listing E k) (S : Finset E) (N : Counts k) :=
  if legal d u N then potential d u N * ends d N * elements d u l S N else 0

def traceSite (d : Well) (u : Fin k → ℝ) (l : Listing E k) (S : Finset E) (Z : Counts k) :=
  (∑ m ∈ Well.space (d.ν+1), contribution d u l S (occupation d u Z m)) / Well.denom d.γ ^ 2

variable [Fintype E]

theorem contribution_converges (hu : properTimes u) (d : Well) (B : ℕ) [NeZero B]
    (l : Listing E k) (S : Finset E) (Z : Counts k) (m : Minima) :
    Tendsto (fun n => d.localWeight S (record l (ticks B n u))
      (d.number (onCells (ticks B n u) Z) m)) atTop
      (𝓝 (contribution d u l S (occupation d u Z m))) := by
  let N := occupation d u Z m
  have he : (fun n => d.localWeight S (record l (ticks B n u))
      (d.number (onCells (ticks B n u) Z) m)) =ᶠ[atTop] (fun n =>
        if legal d u N then d.diagonal (onCells (ticks B n u) N) *
          ends d N * elements d u l S N else 0) := by
    filter_upwards [hu.sorted B] with n hn
    rw [hn.number,Well.localWeight,hn.legal_iff,source_cells,hn.elements]
  refine Tendsto.congr' he.symm ?_
  unfold contribution
  by_cases h : legal d u N
  · simp only [N] at h ⊢
    simp only [ite_eq_left h]
    exact ((potential_converges hu d B _).mul_const _).mul_const _
  simp only [N] at h ⊢
  simp only [ite_eq_right h]
  exact tendsto_const_nhds

theorem trace_converges (hu : properTimes u) (d : Well) (B : ℕ) [NeZero B]
    (l : Listing E k) (S : Finset E) (Z : Counts k) :
    Tendsto (fun n => d.siteSum S (record l (ticks B n u)) (onCells (ticks B n u) Z))
      atTop (𝓝 (traceSite d u l S Z)) := by
  unfold Well.siteSum traceSite
  exact (tendsto_finsetSum _ (fun m _ => contribution_converges hu d B l S Z m)).div_const _

end Clock.Dyson

end Phase
end Ohmic
