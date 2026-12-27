module

public import Ohmic.Straddle

/-! Two freely varying times in each zone, with a delay of order the inverse bath energy. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {M N A : ℕ}

def width (M N : ℕ) := M / (8*N)
def slack (M N A : ℕ) := M / (8*N*A)

abbrev Plan (M N A : ℕ) := Fin N → Fin (width M N) × Fin (slack M N A)

def firstHop (x : Plan M N A) (i : Fin N) := (i.val*M)/N + (x i).1.val + 1

def pace (x : Plan M N A) (p : Fin N × Bool) :=
  if p.2 then firstHop x p.1 else firstHop x p.1 + (x p.1).2.val + 1

theorem slack_le (M N : ℕ) (ha : 0 < A) : slack M N A ≤ width M N :=
  by
    by_cases hn : N = 0
    · simp [slack,width,hn]
    exact Nat.div_le_div_left (Nat.le_mul_of_pos_right _ ha) (by positivity)

theorem half_div {m k : ℕ} (hk : 0 < k) (h : 2*k ≤ m) : m ≤ 2*(m/k)*k := by
  have h₁ : m < (m/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at h₁
  nlinarith

structure Enough (M N A : ℕ) : Prop where
  events : 0 < N
  area : 0 < A
  large : 16*N*A ≤ M

namespace Enough

theorem time (h : Enough M N A) : 0 < M :=
  lt_of_lt_of_le (by have := h.events; have := h.area; positivity) h.large

theorem base (h : Enough M N A) : 16*N ≤ M :=
  (Nat.le_mul_of_pos_right _ h.area).trans h.large

theorem width_lower (h : Enough M N A) : M ≤ 16*N*width M N := by
  refine (half_div (m:=M) (k:=8*N) (by have := h.events; positivity) (by linarith [h.base])).trans ?_
  exact le_of_eq (by unfold width; ring)

theorem slack_lower (h : Enough M N A) : M ≤ 16*N*A*slack M N A := by
  refine (half_div (m:=M) (k:=8*N*A) (by have := h.events; have := h.area; positivity)
    (by linarith [h.large])).trans ?_
  exact le_of_eq (by unfold slack; ring)

theorem planned (h : Enough M N A) (x : Plan M N A) :
    Paced M (slack M N A) (pace x) := by
  refine ⟨h.events,h.time,?_,?_,?_⟩
  · intro i b
    have hi := (x i).1.isLt
    have hi' := (x i).2.isLt.trans_le (slack_le M N h.area)
    have h₁ : (i.val*M)/N + 1 ≤ pace x (i,b) ∧ pace x (i,b) ≤ (i.val*M)/N + 2*width M N := by
      cases b <;> simp only [pace,firstHop,ite_true,Bool.false_eq_true,ite_false] <;> omega
    constructor
    · have hh : i.val*M < ((i.val*M)/N+1)*N :=
        (Nat.div_lt_iff_lt_mul h.events).mp (Nat.lt_succ_self _)
      rw [mul_comm N]
      exact (hh.trans_le (Nat.mul_le_mul_right _ h₁.1)).le
    refine lt_of_le_of_lt (Nat.mul_le_mul_left N h₁.2) ?_
    have he : width M N * (8*N) ≤ M := Nat.div_mul_le_self _ _
    have hj := Nat.div_mul_le_self (i.val*M) N
    nlinarith only [he,hj,h.time]
  · intro i
    simp [pace]
  intro i
  have := (x i).2.isLt
  simp only [pace,ite_true,Bool.false_eq_true,ite_false]
  omega

end Enough

theorem pace_inj : Function.Injective (pace (M:=M) (N:=N) (A:=A)) := by
  intro x y he
  funext i
  have h₁ := congrFun he (i,true)
  have h₂ := congrFun he (i,false)
  simp only [pace,firstHop,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem convoy_inj {B n : ℕ} (h : Enough (B*n) N A) (d : Bool) :
    Function.Injective (fun x : Plan (B*n) N A => convoy B n (pace x) d) :=
  fun x y he => pace_inj ((h.planned x).unique (h.planned y) he)

end Clock

end Phase
end Ohmic
