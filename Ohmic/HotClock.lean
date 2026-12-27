module

public import Ohmic.HotLocal
public import Ohmic.HotForce

/-! The finite mass for open or closed sources in units of the static local traces. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {A : E → V → ℤ} {H : E → Finset V} {m : Matter}

variable [Fintype V] {S : Finset V}

def scaleBy (V : Type) [Fintype V] (m : Matter) (n : ℕ) :=
  ∏ _ : V, refSite m.d (bins m.b) n

theorem scale_pos (h : m.Proper) (V : Type) [Fintype V] (n : ℕ) : 0 < scaleBy V m n :=
  prod_pos fun _ _ => ref_pos h.well

omit [DecidableEq E] in
theorem scaled (h : m.Proper) (H : E → Finset V) (A : E → V → ℤ) (S : Finset V)
    (x : m.History E n) :
    scaleBy V m n * stateWeight (bare m.b m.J) (rule H A m S) x =
      m.weight H A x * bit (∀ i, permit A S i x) := by
  by_cases he : ∀ i, permit A S i x
  · rw [bit_true he,mul_one,stateWeight,mul_left_comm,Matter.weight,stateWeight]
    unfold scaleBy
    rw [← prod_mul_distrib]
    exact congrArg (_ * ·) (prod_congr rfl fun i _ => by
      rw [rule,ite_eq_left (he i),mul_div_cancel₀ _ (ref_pos h.well).ne'])
  rw [bit_false he,mul_zero,stateWeight]
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [prod_eq_zero (mem_univ i) (show rule H A m S i x = 0 by rw [rule,ite_eq_right hi]),
    mul_zero,mul_zero]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem net_eq (A : E → V → ℤ) (x : E → Stream B n) (i : V) (s : Bool) :
    balance A (flows x) (i,s) = transfer A s x i := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem closed_iff (A : E → V → ℤ) (x : E → Stream B n) :
    (∀ i, permit A ∅ i x) ↔ balance A (flows x) = 0 := by
  constructor
  · intro h
    ext ⟨i,s⟩
    exact (h i).2.resolve_left (notMem_empty _) s
  intro h i
  have ht (s) : transfer A s x i = 0 := congrFun h (i,s)
  simp [permit,moderate,ht]

theorem closed_mass (h : m.Proper) (H : E → Finset V) (A : E → V → ℤ) (n : ℕ) :
    scaleBy V m n * part (bare m.b m.J) (rule (n:=n) H A m ∅) =
      finiteSum H A m n (fun z => bit (balance A z = 0)) := by
  simp only [part,mul_sum,scaled h,closed_iff,finiteSum]

theorem insert_bound (h : warm m) (hw : Wires H A) (n : ℕ) (v : V) (S : Finset V) :
    part (bare m.b m.J) (rule (n:=n) H A m (insert v S)) ≤
      2 * part (bare m.b m.J) (rule (n:=n) H A m S) := by
  apply (is_small h hw n).compare (rule_modest h hw _ n).weaken
    (rule_modest h hw _ n).weaken (v:=v)
  intro i hi
  funext x
  have hx : permit A (insert v S) i x ↔ permit A S i x := by simp [permit,hi]
  simp only [rule,hx]

end Ohmic.Phase.Clock.Dyson.Hot
