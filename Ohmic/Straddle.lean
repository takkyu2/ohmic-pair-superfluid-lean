module

public import Ohmic.Pacing

/-! The exact number of pulses crossing a holding cell, with a uniform energy bound. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n N D : ℕ} {s : Fin N × Bool → ℕ}

def straddle (s : Fin N × Bool → ℕ) (t : ℕ) :=
  univ.filter fun i => s (i,true) < t ∧ t ≤ s (i,false)

namespace Paced

theorem at_most_one (h : Paced (B*n) D s) (t : ℕ) : (straddle s t).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (not_lt_of_ge (hj₁.le.trans hi₂) ((h.inZone i false).before (h.inZone j true) hij)).elim
  · exact hij
  exact (not_lt_of_ge (hi₁.le.trans hj₂) ((h.inZone j false).before (h.inZone i true) hij)).elim

theorem count_diff (h : Paced (B*n) D s) (t : ℕ) :
    passed (fun i => s (i,true)) t =
      (straddle s t).card + passed (fun i => s (i,false)) t := by
  let a := univ.filter (fun i => s (i,true) < t)
  let b := univ.filter (fun i => s (i,false) < t)
  have hb : b ⊆ a := fun i hi => mem_filter.mpr ⟨mem_univ _,(h.order i).trans (mem_filter.mp hi).2⟩
  have he : straddle s t = a \ b := by
    ext i
    simp [straddle,a,b]
  rw [he]
  exact (card_sdiff_add_card_eq_card hb).symm

theorem pulse_count (h : Paced (B*n) D s) (d : Bool) (a : Time B n) :
    (signal (convoy B n s d) a : ℝ)^2 =
      ∑ i : Fin N, if s (i,true) < elapsed a ∧ elapsed a ≤ s (i,false) then (1:ℝ) else 0 := by
  rw [signal_eq,h.amps_eq,h.amps_eq,h.count_diff,← sub_mul,Nat.cast_add,add_sub_cancel_right,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (↑(((straddle s (elapsed a)).card:ℤ)*orient d):ℝ)^2 = ((straddle s (elapsed a)).card:ℝ)
  have hh : (straddle s (elapsed a)).card = 0 ∨ (straddle s (elapsed a)).card = 1 := by
    have := h.at_most_one (elapsed a)
    omega
  cases d <;> rcases hh with he|he <;> norm_num [he,orient]

theorem energy_le (h : Paced (B*n) D s) (d : Bool) :
    energy (convoy B n s d) ≤ cell B n * (N * (2*D) : ℕ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by simpa [he] using h.time
  have hu (i : Fin N) :
      ∑ a : Time B n, (if s (i,true) < elapsed a ∧ elapsed a ≤ s (i,false) then (1:ℝ) else 0)
        ≤ ((2*D:ℕ) : ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (holding_cells B hn _ _).trans (Nat.mul_le_mul_left 2 (h.gap i))
  have hh := sum_le_sum (s:=univ) fun i _ => hu i
  rw [sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  simp only [energy,mean,h.pulse_count,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,cell]
  push_cast at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Paced

end Clock

end Phase
end Ohmic
