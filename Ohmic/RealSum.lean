module

public import Ohmic.Polymer

/-! Real positivity and bounded one-site likelihood ratios from the local expansion. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace LocalSum

variable {V : Type} [DecidableEq V] {N : V → Finset V} {a b : Finset V → ℂ}
    {U : Finset V} {x : V}

def RealOn (a : Finset V → ℂ) : Prop := ∀ S, (a S).im = 0

theorem z_real (hr : RealOn a) (U : Finset V) : (z a U).im = 0 := by
  simp [z_eq,Complex.im_sum,hr _]

theorem changed (h : Sparse N a) (hr : RealOn a) (hx : x ∉ U)
    (hp : 0 ≤ (z a U).re) :
    |(z a (insert x U)).re - (z a U).re| ≤ (z a U).re / 16 := by
  have he : ‖z a U‖ = (z a U).re := by
    calc
      _ = ‖((z a U).re : ℂ)‖ := congrArg norm (Complex.ext (z:=z a U) (w:=↑(z a U).re) rfl (z_real hr U))
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg hp]
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact (delta h (estimate h U) hx).trans_eq (by rw [he])

theorem positive (h : Sparse N a) (hr : RealOn a) (U : Finset V) : 0 < (z a U).re := by
  induction U using Finset.induction_on with
  | empty => simp [z_eq,h.unit]
  | @insert i U hi ih => linarith [(abs_le.mp (changed h hr hi ih.le)).1]

theorem ratio (ha : Sparse N a) (ra : RealOn a) (hb : Sparse N b) (rb : RealOn b)
    (he : ∀ S, x ∉ S → a S = b S) (U : Finset V) : (z a U).re ≤ 2 * (z b U).re := by
  have hz (W : Finset V) (hw : x ∉ W) : z a W = z b W := by
    rw [z_eq,z_eq]
    exact sum_congr rfl fun S hS => he S (fun hx => hw (mem_powerset.mp hS hx))
  by_cases hx : x ∈ U
  · rw [← insert_erase hx]
    have h₁ := (abs_le.mp (changed ha ra (notMem_erase x U) (positive ha ra _).le)).2
    have h₂ := (abs_le.mp (changed hb rb (notMem_erase x U) (positive hb rb _).le)).1
    rw [hz _ (notMem_erase x U)] at h₁
    linarith only [h₁,h₂,positive hb rb (U.erase x)]
  rw [hz U hx]
  linarith [positive hb rb U]

end LocalSum

end Phase
end Ohmic
