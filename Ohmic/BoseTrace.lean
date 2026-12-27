module

public import Ohmic.StartLabel
public import Ohmic.TraceSite

/-! The site trace uses physical initial occupations and the unscaled hopping matrix elements. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

variable {E : Type} [DecidableEq E] {k : ℕ} {d : Well}

def factor (N : Counts k) (s : Bool) (S T : Finset (Fin k)) :=
  Real.sqrt ((max (N s S) (N s T) : ℤ) : ℝ)

def jumps (u : Fin k → ℝ) (l : Listing E k) (S : Finset E) (N : Counts k) :=
  ∏ i, if indexOf l i ∈ S then factor N (l i).2.1 (older u (u i)) (after u i) else 1

def trace (d : Well) (u : Fin k → ℝ) (l : Listing E k) (S : Finset E) (Z : Counts k) :=
  ∑ m ∈ Well.space (d.ν+1),
    let N := fromStart Z m
    if legal d u N then potential d u N * ends d N * jumps u l S N else 0

def units (d : Well) (l : Listing E k) (S : Finset E) :=
  ∏ i, if indexOf l i ∈ S then Real.sqrt d.ν else 1

theorem factor_eq (hd : d.Proper) (N : Counts k) (s : Bool) (S T : Finset (Fin k)) :
    factor N s S T = Real.sqrt d.ν * root d N s S T := by
  have hp : 0 < (d.ν:ℝ) := by exact_mod_cast hd.pos
  rw [root,Real.sqrt_div' _ hp.le,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  rfl

theorem jumps_eq (hd : d.Proper) (u : Fin k → ℝ) (l : Listing E k) (S : Finset E) (N : Counts k) :
    jumps u l S N = units d l S * elements d u l S N := by
  rw [jumps,units,elements,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split
  · exact factor_eq hd ..
  simp

theorem trace_eq (hd : d.Proper) (u : Fin k → ℝ) (l : Listing E k) (S : Finset E)
    (Z : Counts k) (hz : ∀ s, Z s ∅ = 0) :
    trace d u l S Z = units d l S * Well.denom d.γ^2 * traceSite d u l S Z := by
  rw [traceSite,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (Well.denom_pos hd.warm).ne')]
  unfold trace
  rw [reindex d u hz (fun N => potential d u N * ends d N * jumps u l S N),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [contribution,jumps_eq hd]
  split <;> ring

end Micro

end Clock.Dyson

end Phase
end Ohmic
