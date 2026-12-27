module

public import Ohmic.HotClock
public import Ohmic.HotChannel
public import Ohmic.BoseCorrelation

/-! Open pair and one-boson sectors from the same relaxation of two local balance constraints. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V : Type} [DecidableEq V]

structure Test (x y : V) (q : V × Bool → ℤ) : Prop where
  bounded : Micro.support q
  ends : ∀ i, i ∉ ({x,y} : Finset V) → ∀ s, q (i,s) = 0
  recover : ∃ s, ∀ v, q (v,s) = dip x y v

theorem pair_test (x y : V) : Test x y (duo (dip x y)) := by
  refine ⟨fun i => Micro.dip_le x y i.1,?_,true,fun _ => rfl⟩
  intro i hi s
  simp only [mem_insert,mem_singleton,not_or] at hi
  simp [duo,dip,hi.1,hi.2]

theorem one_test (x y : V) (s : Bool) : Test x y (one s (dip x y)) := by
  refine ⟨fun i => ?_,?_,s,fun _ => by simp [one]⟩
  · unfold one
    split
    · exact Micro.dip_le ..
    norm_num
  intro i hi t
  simp only [mem_insert,mem_singleton,not_or] at hi
  simp [one,dip,hi.1,hi.2]

variable {E : Type} [Fintype E] {m : Matter} {q : V × Bool → ℤ} {A : E → V → ℤ}
    {x y : V} {n : ℕ} {b : E → V × V} {d : V → ℕ} {l : ℕ}

theorem Test.allowed (h : Test x y q) {B : ℕ} {u : E → Stream B n}
    (he : balance A (flows u) + q = 0) (i : V) : permit A {x,y} i u := by
  have ha (s : Bool) : transfer A s u i = -q (i,s) :=
    congrFun (eq_neg_of_add_eq_zero_left he) (i,s)
  refine ⟨fun s => ?_,or_iff_not_imp_left.mpr (fun hi s => ?_)⟩
  · rw [ha,abs_neg]
    exact h.bounded _
  rw [ha,h.ends i hi,neg_zero]

variable [Fintype V] [DecidableEq E]

theorem source_eq (h : Test x y q) (hm : m.Proper) (H : E → Finset V)
    (A : E → V → ℤ) (n : ℕ) :
    finiteSum H A m n (fun z => bit (balance A z + q = 0)) =
      scaleBy V m n * track (bare m.b m.J) (rule (n:=n) H A m {x,y})
        (fun u => balance A (flows u) + q = 0) := by
  rw [finiteSum,track,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_assoc,scaled hm]
  by_cases he : balance A (flows u) + q = 0
  · rw [bit_true (h.allowed he),mul_one]
  rw [bit_false he,mul_zero,mul_zero]

end Ohmic.Phase.Clock.Dyson.Hot
