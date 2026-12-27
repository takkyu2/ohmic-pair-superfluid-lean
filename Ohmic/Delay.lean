module

public import Ohmic.Calibrate
public import Ohmic.Script

/-! Holding-time cost of a single neutral pair. The last cell is included. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {n B : ℕ}

def delay (p : Span n) := p.val.2.val - p.val.1.val

def duration (x : Word Slot n) := ∑ k : Fin (n+1), ((pre (markCharge diff) x k.val : ℤ) : ℝ)^2

theorem draw_pre (p : Span n) (m : Mark) (f : Bool) (k : ℕ) :
    pre (markCharge diff) (draw p m f) k =
      if p.val.1.val < k ∧ k ≤ p.val.2.val then diff m else 0 := by
  rw [pre,draw_sum p m f (fun i z => if i.val < k then markCharge diff z else 0)
    (by simp [markCharge])]
  have h := p.property
  simp only [markCharge,Option.elim_some]
  split_ifs <;> first | exact mate_neutral m f | solve | simp | omega

theorem duration_draw (p : Span n) (m : Mark) (f : Bool) :
    duration (draw p m f) = delay p := by
  have h (k : Fin (n+1)) : ((pre (markCharge diff) (draw p m f) k.val : ℤ) : ℝ)^2 =
      if k ∈ Ioc p.val.1.castSucc p.val.2.castSucc then (1:ℝ) else 0 := by
    simp only [draw_pre,mem_Ioc]
    change _ = if p.val.1.val < k.val ∧ k.val ≤ p.val.2.val then _ else _
    split
    · exact_mod_cast diff_sq m
    simp
  rw [duration]
  simp only [h,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  simp [Fin.card_Ioc,delay]

theorem duration_idle (n : ℕ) : duration (idle n) = 0 := by
  simp [duration,idle,markCharge,pre]

theorem energy_paired {x : Stream B n} (h : paired x) :
    energy x = cell B n * ∑ b, duration (x b) := by
  simp only [energy,mean,h.signal,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,cell,duration]

def sliceCost (u l : ℝ) (x : Word Slot n) :=
  if simple x then u ^ marks x * Real.exp (-(l * duration x)) else 0

def pulses (u l : ℝ) (x : Stream B n) := ∏ b, sliceCost u l (x b)

def geom (u l : ℝ) (n : ℕ) := ∑ p : Span n, u^2 * Real.exp (-(l * delay p))

theorem slice_nn {u : ℝ} (hu : 0 ≤ u) (l : ℝ) (x : Word Slot n) :
    0 ≤ sliceCost u l x := by unfold sliceCost; split <;> positivity

theorem pulses_nn {u : ℝ} (hu : 0 ≤ u) (l : ℝ) (x : Stream B n) :
    0 ≤ pulses u l x := prod_nonneg fun _ _ => slice_nn hu l _

theorem pulses_eq (u a : ℝ) (x : Stream B n) :
    pulses u (a * cell B n) x = if paired x then u ^ visits x * absorb a x else 0 := by
  by_cases hx : paired x
  · rw [ite_eq_left hx]
    have he (b) : sliceCost u (a * cell B n) (x b) =
        u ^ marks (x b) * Real.exp (-(a * cell B n * duration (x b))) :=
      ite_eq_left (hx b)
    simp only [pulses,he,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Real.exp_sum,
      sum_neg_distrib,← mul_sum,absorb,energy_paired hx,visits,marks,mul_assoc]
  rw [ite_eq_right hx]
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem geom_nn (u l : ℝ) (n : ℕ) : 0 ≤ geom u l n := sum_nonneg fun _ _ => by positivity

end Clock

end Phase
end Ohmic
