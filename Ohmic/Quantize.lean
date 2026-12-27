module

public import Ohmic.PoissonSum
public import Mathlib.MeasureTheory.Function.Floor

/-! Each event time is sent to an exactly uniform slot of a regular grid. -/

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
open Set (Ico Ioo)

variable {B n : ℕ} [NeZero B] [NeZero n]

def decode (B n : ℕ) [NeZero B] [NeZero n] (j : ℕ) : Stamp B n :=
  finProdFinEquiv.symm ⟨j%(B*n),Nat.mod_lt _ (Nat.mul_pos (NeZero.pos B) (NeZero.pos n))⟩

def tag (B n : ℕ) [NeZero B] [NeZero n] (t : ℝ) := decode B n ⌊t * ↑(B*n)⌋₊

theorem tag_meas (B n : ℕ) [NeZero B] [NeZero n] : Measurable (tag B n) :=
  (measurable_of_countable (decode B n)).comp ((measurable_id.mul measurable_const).nat_floor)

theorem tag_rank {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    rank (tag B n t) = ⌊t * ↑(B*n)⌋₊ := by
  have hh : ⌊t * ↑(B*n)⌋₊ < B*n := by
    have ht' := ht.1
    rw [Nat.floor_lt (by positivity)]
    exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos B) (NeZero.pos n))) ht.2
  rw [← rank_eq,tag,decode,Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt hh

def tile (a : Stamp B n) := Ico (rank a / (↑(B*n):ℝ)) (((rank a:ℝ)+1)/↑(B*n))

theorem tile_sub (a : Stamp B n) : tile a ⊆ Ico (0:ℝ) 1 := by
  have h : 0 < (↑(B*n):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos B) (NeZero.pos n))
  exact Set.Ico_subset_Ico (by positivity)
    ((div_le_one h).mpr (by exact_mod_cast rank_lt a))

theorem tile_mem (a : Stamp B n) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    tag B n t = a ↔ t ∈ tile a := by
  have h : 0 < (↑(B*n):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos B) (NeZero.pos n))
  have ht' := ht.1
  rw [← rank_inj.eq_iff,tag_rank ht,Nat.floor_eq_iff (by positivity),tile,
    Set.mem_Ico,div_le_iff₀ h,lt_div_iff₀ h]

theorem unit_rewrite : unitTime = volume.restrict (Ico (0:ℝ) 1) := by
  exact Measure.restrict_congr_set Ioo_ae_eq_Ico

theorem unit_ae : ∀ᵐ t ∂unitTime, t ∈ Ico (0:ℝ) 1 := by
  rw [unit_rewrite]
  exact ae_restrict_mem measurableSet_Ico

theorem tag_mass (a : Stamp B n) :
    unitTime (tag B n ⁻¹' {a}) = ENNReal.ofReal ((↑(B*n):ℝ)⁻¹) := by
  have he : (tag B n ⁻¹' {a}) ∩ Ico (0:ℝ) 1 = tile a := by
    ext t
    constructor
    · exact fun h => (tile_mem a h.2).mp h.1
    exact fun h => ⟨(tile_mem a (tile_sub a h)).mpr h,tile_sub a h⟩
  rw [unit_rewrite,Measure.restrict_apply ((tag_meas B n) (measurableSet_singleton a)),he,
    tile,Real.volume_Ico]
  congr 1
  ring

end Clock.Dyson

end Phase
end Ohmic
