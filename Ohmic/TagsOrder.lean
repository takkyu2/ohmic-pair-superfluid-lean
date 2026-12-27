module

public import Ohmic.Allocation

/-! Event order stabilizes under slot discretization. An observation uses one extra cell per bin. -/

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
open Set (Ico)

variable {B n k : ℕ} [NeZero B] {s t : ℝ}

def tick (B n : ℕ) [NeZero B] (t : ℝ) := rank (tag B (n+1) t)

def observer (B n : ℕ) [NeZero B] (t : ℝ) := tag B (n+2) t

def ticks (B n : ℕ) [NeZero B] (u : Fin k → ℝ) := tags B (n+1) u

theorem tick_bounds (B n : ℕ) [NeZero B] (ht : t ∈ Ico (0:ℝ) 1) :
    (tick B n t:ℝ) ≤ t * ↑(B*(n+1)) ∧ t * ↑(B*(n+1)) < tick B n t + (1:ℝ) := by
  have h := ht.1
  rw [tick,tag_rank ht]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem gap_limit (B : ℕ) [NeZero B] (h : s < t) :
    Tendsto (fun n : ℕ => (t-s)*↑(B*(n+1))) atTop atTop := by
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr (NeZero.pos _)
  simp only [Nat.cast_mul,← mul_assoc]
  exact Tendsto.const_mul_atTop (by positivity : 0 < (t-s)*(B:ℝ))
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem tick_order (B : ℕ) [NeZero B] (hs : s ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Ico (0:ℝ) 1) (h : s < t) :
    ∀ᶠ n in atTop, tick B n s < tick B n t := by
  filter_upwards [(gap_limit B h).eventually (eventually_gt_atTop (1:ℝ))] with n hn
  have he : (tick B n s:ℝ) < tick B n t := by
    linarith only [hn,(tick_bounds B n hs).1,(tick_bounds B n ht).2]
  exact_mod_cast he

def sorted (u : Fin k → ℝ) (y : Fin k → Stamp B n) :=
  Function.Injective y ∧ ∀ i j, rank (y i) < rank (y j) ↔ u i < u j

theorem properTimes.sorted {u : Fin k → ℝ} (hu : properTimes u) (B : ℕ) [NeZero B] :
    ∀ᶠ n in atTop, Dyson.sorted u (ticks B n u) := by
  have h (i j : Fin k) : ∀ᶠ n in atTop, u i < u j → tick B n (u i) < tick B n (u j) := by
    by_cases hi : u i < u j
    · exact (tick_order B (hu.1 i) (hu.1 j) hi).mono fun n hn _ => hn
    exact .of_forall fun _ he => (hi he).elim
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with n hn
  have he (i j) (h' : u i < u j) :
      rank (ticks B n u i) < rank (ticks B n u j) := hn i j h'
  constructor
  · intro i j h'
    exact hu.2 (le_antisymm (le_of_not_gt (fun hl => (he j i hl).ne (congrArg _ h'.symm)))
      (le_of_not_gt fun hl => (he i j hl).ne (congrArg _ h')))
  intro i j
  refine ⟨fun hij => ?_,he i j⟩
  rcases lt_trichotomy (u i) (u j) with hl|hl|hl
  · exact hl
  · exact (hij.ne (congrArg _ (congrArg _ (hu.2 hl)))).elim
  exact (not_lt.mpr (he j i hl).le hij).elim

omit [NeZero B] in
theorem observed_rank (a : Time B n) :
    rank a = elapsed a + a.1.val := by
  unfold rank elapsed
  ring

theorem observer_bounds (B n : ℕ) [NeZero B] (ht : t ∈ Ico (0:ℝ) 1) :
    (elapsed (observer B n t):ℝ) ≤ t*↑(B*(n+1)) + B ∧
    t*↑(B*(n+1)) < (elapsed (observer B n t):ℝ) + B + 1 := by
  have he := tick_bounds B (n+1) ht
  have hh : tick B (n+1) t = elapsed (observer B n t) + (observer B n t).1.val :=
    observed_rank (n:=n+1) _
  have hb : ((observer B n t).1.val:ℝ) < B := by exact_mod_cast (observer B n t).1.isLt
  rw [hh,Nat.cast_add,Nat.mul_succ B (n+1),Nat.cast_add] at he
  constructor <;> nlinarith [he.1,he.2,ht.1,ht.2,
    show 0 ≤ ((observer B n t).1.val:ℝ) by positivity,show 0 ≤ (B:ℝ) by positivity]

end Clock.Dyson

end Phase
end Ohmic
