module

public import Ohmic.LocalBose

/-! Uniform domination by the compensated bath alone, including the two physical sources. -/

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

namespace Well

variable {E V : Type} [Fintype E] [DecidableEq V] {B n : ℕ} [NeZero B]
    {d : Well} {H : E → Finset V} {A : E → V → ℤ}
    {g N : Numbers B n} {m : Minima} {v : ℝ}

def factors (s : Finset E) (v : ℝ) (x : E → Stream B n) :=
  ∏ e ∈ s, v ^ visits (x e)

omit [Fintype E] [NeZero B] in
theorem factors_nn (s : Finset E) (hv : 0 ≤ v) (x : E → Stream B n) :
    0 ≤ factors s v x := prod_nonneg fun _ _ => pow_nonneg hv _

omit [Fintype E] [NeZero B] in
theorem factors_le (s : Finset E) (hv : 0 ≤ v) (hu : v ≤ 1) (x : E → Stream B n) :
    factors s v x ≤ 1 := by
  simp only [factors,Finset.prod_pow_eq_pow_sum]
  exact pow_le_one₀ hv hu

variable (hd : d.Proper)
include hd

omit [Fintype E] [NeZero B] in
theorem internal_estimate (ha : d.admitted N) (hi : d.innerBand N v) (hv : 0 ≤ v)
    (s : Finset E) (x : E → Stream B n) :
    d.internal s x N ∈ Set.Icc (factors s v x) 1 := by
  have hh (e) := leg_estimate hd ha hi hv (x e)
  exact ⟨prod_le_prod₀ (fun _ _ => pow_nonneg hv _) (fun e _ => (hh e).1),
    le_trans (prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun e _ => (pow_nonneg hv _).trans (hh e).1)
      (fun e _ => (hh e).2)) (by simp)⟩

omit [Fintype E] in
theorem local_estimate (s : Finset E) (x : E → Stream B n) (g m) :
    d.localWeight s x (d.number g m) ∈ Set.Icc 0 (double d.γ 0 m) := by
  unfold localWeight
  split
  · rename_i h
    have hs := source_estimate hd h h.zero_band le_rfl zero_le_one
    have hi := internal_estimate hd h h.zero_band le_rfl s x
    have hs' : 0 ≤ d.sourceFactor (d.number g m) := (sq_nonneg _).trans hs.1
    have hi' := (factors_nn _ le_rfl x).trans hi.1
    have hh := (d.diagonal_pos (d.number g m)).le
    refine ⟨mul_nonneg (mul_nonneg hh hs') hi',?_⟩
    exact (mul_le_of_le_one_right (mul_nonneg hh hs') hi.2).trans
      ((mul_le_of_le_one_right hh hs.2).trans (diagonal_upper hd h))
  exact ⟨le_rfl,(double_pos ..).le⟩

omit [Fintype E] in
theorem site_estimate (s : Finset E) (x : E → Stream B n) (g) :
    d.siteSum s x g ∈ Set.Icc 0 1 := by
  unfold siteSum
  have hz := denom_pos hd.warm
  refine ⟨div_nonneg (sum_nonneg fun m _ => (local_estimate hd s x g m).1) (sq_nonneg _),
    (div_le_one (by positivity)).mpr ?_⟩
  exact (sum_le_sum fun m _ => (local_estimate hd s x g m).2).trans (double_le hd.warm _)

theorem particles_estimate (H : E → Finset V) (A : E → V → ℤ) (i : V) (x : E → Stream B n) :
    d.particles H A i x ∈ Set.Icc 0 1 := by
  unfold particles
  split
  · exact site_estimate hd _ _ _
  exact ⟨zero_le_one,le_rfl⟩

theorem physical_nn (H : E → Finset V) (A : E → V → ℤ) (w C : ℝ) (i) (x : E → Stream B n) :
    0 ≤ d.physical H A w C i x :=
  mul_nonneg (particles_estimate hd H A i x).1 (Real.exp_pos _).le

theorem physical_le (H : E → Finset V) (A : E → V → ℤ) (w C : ℝ) (i) (x : E → Stream B n) :
    d.physical H A w C i x ≤ bath A w C (instant B n) i x :=
  mul_le_of_le_one_left (Real.exp_pos _).le (particles_estimate hd H A i x).2

end Well

end Clock

end Phase
end Ohmic
