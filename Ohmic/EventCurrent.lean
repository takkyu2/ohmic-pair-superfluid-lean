module

public import Ohmic.Prefixes

/-! An edge current and its vertex increments obtained from the list of unit jumps. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {B n k : ℕ} {E V : Type} {u : Fin k → ℝ} {t : Fin k → Stamp B n}

abbrev Current (E : Type) := E → Bool → ℤ

def flows (y : E → Stream B n) : Current E := fun e s => flux s (y e)

def rise (A : E → V → ℤ) (l : Listing E k) (v : V) (s : Bool) (S : Finset (Fin k)) :=
  ∑ i ∈ S, hop s (l i).2 * A (indexOf l i) v

theorem sorted.layout (h : sorted u t) (l : Listing E k) :
    distinct (Dyson.layout B n k E (l,t)) := by
  intro i j hij
  exact h.1 (congrArg Prod.snd hij)

variable [DecidableEq E]

def current (l : Listing E k) : Current E :=
  fun e s => ∑ i, if indexOf l i = e then hop s (l i).2 else 0

theorem abs_current (l : Listing E k) (e s) : |current l e s| ≤ (k:ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (z : Mark) : |hop s z| ≤ 1 := by
    rcases z with ⟨a,b⟩
    cases a <;> cases b <;> cases s <;> decide
  exact (sum_le_card_nsmul _ _ 1 fun i _ => by split <;> simp [hh]).trans_eq (by simp)

variable [Fintype E]

theorem current_eq {l : Listing E k} (h : distinct (layout B n k E (l,t))) :
    flows (record l t) = current l := by
  ext e s
  let f (p : Position E B n) (z : Slot) := if p.1 = e then markCharge (hop s) z else 0
  have he := sum_assign h f (by simp [f,markCharge])
  rw [Fintype.sum_prod_type,sum_comm] at he
  simp only [f,sum_ite_eq',mem_univ,ite_true] at he
  rw [flows,flux_flat]
  exact he

theorem level_eq {l : Listing E k} (h : distinct (layout B n k E (l,t)))
    (A : E → V → ℤ) (v s a) :
    level A v (record l t) s a = rise A l v s (seen t a) := by
  let f (p : Position E B n) (z : Slot) :=
    (if rank p.2 < elapsed a then markCharge (hop s) z else 0) * A p.1 v
  have he := sum_assign h f (by simp [f,markCharge])
  rw [Fintype.sum_prod_type] at he
  simp only [level,path,amps,cursor_flat,sum_mul,rise,seen,sum_filter]
  refine he.trans ?_
  refine sum_congr rfl fun i _ => ?_
  simp [f,layout,indexOf,ite_mul,markCharge]

open Tensor

def divergence (A : E → V → ℤ) (j : Current E) (v : V) (s : Bool) :=
  net A (fun e => j e s) v

theorem transfer_eq {l : Listing E k} (h : distinct (layout B n k E (l,t)))
    (A : E → V → ℤ) (v s) :
    transfer A s (record l t) v = divergence A (current l) v s := by
  rw [← current_eq h]
  rfl

theorem divergence_eq (A : E → V → ℤ) (l : Listing E k) (v s) :
    divergence A (current l) v s = rise A l v s univ := by
  simp only [divergence,current,net,sum_mul]
  rw [sum_comm]
  simp [ite_mul,rise]

end Clock.Dyson

end Phase
end Ohmic
