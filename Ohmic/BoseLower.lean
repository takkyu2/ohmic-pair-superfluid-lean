module

public import Ohmic.WellWindow

/-! A common lower bound per site and per incident jump on the full occupation sum. -/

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

variable {B n D : ℕ} [NeZero B] {E V : Type} [DecidableEq V] [Fintype E]
    {d : Well} {g : Numbers B n} {v η : ℝ}
    (hd : d.Window D v η)

theorem space_sub {H M : ℕ} (hh : H ≤ M) : space H ⊆ space M :=
  product_subset_product (range_mono hh) (range_mono hh)

include hd

omit [Fintype E] in
theorem local_lower {H : ℕ} (hh : (H:ℝ)+D+v^2*d.ν ≤ d.ν) (hg : bounded g D)
    (s : Finset E) (x : E → Stream B n) (m) (hm : m ∈ space H) :
    double d.γ (D+2) m * Real.exp (-(d.U * d.ν^2)) * v^2 * factors s v x ≤
      d.localWeight s x (d.number g m) := by
  obtain ⟨ha,hi⟩ := allowed_window hg hm hh
  rw [localWeight,ite_eq_left ha]
  have hs := source_estimate hd.proper ha hi hd.vpos hd.vle
  have ht := internal_estimate hd.proper ha hi hd.vpos s x
  exact mul_le_mul (mul_le_mul (diagonal_lower hd.proper ha hg) hs.1 (sq_nonneg _)
    (d.diagonal_pos _).le) ht.1 (factors_nn _ hd.vpos _)
    (mul_nonneg (d.diagonal_pos _).le ((sq_nonneg _).trans hs.1))

omit [Fintype E] in
theorem site_lower (s : Finset E) (x : E → Stream B n) (hg : bounded g D) :
    η * factors s v x ≤ d.siteSum s x g := by
  obtain ⟨H,hH,hh,he⟩ := hd.enough
  have hz := denom_pos hd.proper.warm
  rw [siteSum,le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right he (factors_nn _ hd.vpos _)).trans ?_
  rw [← double_sum,sum_mul,sum_mul,sum_mul]
  exact (sum_le_sum (local_lower hd hh hg s x)).trans
    (sum_le_sum_of_subset_of_nonneg (space_sub hH)
      fun m _ _ => (local_estimate hd.proper s x g m).1)

theorem particles_lower {H : E → Finset V} {A : E → V → ℤ} {i : V}
    {x : E → Stream B n} (hu : η ≤ 1) (hg : moderate A i x → bounded (level A i x) D) :
    η * factors (Thin.incident H i) v x ≤ d.particles H A i x := by
  unfold particles
  split
  · rename_i hh
    exact site_lower hd _ _ (hg hh)
  exact (mul_le_of_le_one_left (factors_nn _ hd.vpos _) hu).trans
    (factors_le _ hd.vpos hd.vle _)

end Well

end Clock

end Phase
end Ohmic
