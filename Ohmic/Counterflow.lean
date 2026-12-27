module

public import Ohmic.Scalars
public import Ohmic.Stiff
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential disappearance of the reverse stiffness, uniformly in the measurement axis. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {m : Matter} {c : Scheme m} {ρ r : ℝ}

theorem relative_eq (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (a : E → ℤ) :
    chance H A m false a = relativeChance H A m a := by
  simp only [chance,relativeChance,wind_false]

def rateBox (d n : ℕ) := (QXY.side n:ℝ)^d * (1/2:ℝ)^(n+3)

theorem rate_pos (d n : ℕ) : 0 < rateBox d n := by
  unfold rateBox QXY.side
  positivity

theorem rate_zero (d : ℕ) : Tendsto (rateBox d) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one d (r:=1/2) (by norm_num) (by norm_num)
  have ht := ((h.comp (tendsto_add_atTop_nat 4)).mul_const 2)
  rw [zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  change (↑(n+4:ℕ):ℝ)^d * (1/2:ℝ)^(n+3+1) * 2 = rateBox d n
  rw [pow_succ (1/2:ℝ),rateBox,QXY.side]
  ring

theorem sqrt_rate_zero (d : ℕ) (C : ℝ) :
    Tendsto (fun n => C * Real.sqrt (rateBox d n)) atTop (𝓝 0) := by
  simpa using (rate_zero d).sqrt.const_mul C

theorem reverse2 (hc : c.works rarity) (hb : Budget c ρ r) (n : ℕ) (i : Bool) :
    stiff2 m n false i ≤ roof c ρ r * Real.sqrt (rateBox 2 n) := by
  apply stiffness_bound hc (plane_wires n) hb (plane_axes n) false i (rate_pos 2 n)
  rw [relative_eq,seam2_eq]
  simpa only [rateBox,planeA,card_site,Nat.cast_pow] using rare2 hc n i

theorem reverse3 (hc : c.works rarity) (hb : Budget c ρ r) (n : ℕ) (i : Cube.Axis) :
    stiff3 m n false i ≤ roof c ρ r * Real.sqrt (rateBox 3 n) := by
  apply stiffness_bound hc (solid_wires n) hb (solid_axes n) false i (rate_pos 3 n)
  rw [relative_eq]
  simpa only [rateBox,solidA,seam3,size3,Nat.cast_pow] using rare3 hc n i

theorem counter2 (hc : c.works rarity) (hb : Budget c ρ r) (i : ℕ → Bool) :
    Tendsto (fun n => stiff2 m n false (i n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sqrt_rate_zero 2 _)
    (fun _ => stiffness_nn _ _ hc.proper _ _ _) (fun n => reverse2 hc hb n (i n))

theorem counter3 (hc : c.works rarity) (hb : Budget c ρ r) (i : ℕ → Cube.Axis) :
    Tendsto (fun n => stiff3 m n false (i n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sqrt_rate_zero 3 _)
    (fun _ => stiffness_nn _ _ hc.proper _ _ _) (fun n => reverse3 hc hb n (i n))

end Clock.Dyson

end Phase
end Ohmic
