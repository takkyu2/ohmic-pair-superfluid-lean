module

public import Ohmic.BoundaryFlow

/-! Conservation forces a long exceptional path for a single open current or for a relative winding. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {U : Finset V} {b : E → V × V} {z : Current E} {d : V → ℕ}
    {x y : V} {s : Bool} {a : E → ℤ} {n : ℕ}

theorem open_walk (ht : protectedEdges b z U)
    (hd : balance (flowCharge b) z + one s (dip x y) = 0)
    (hr : changes b 0 d) (hxy : d x + n ≤ d y) :
    walk (ball (corners b)) n x U := by
  cases n with
  | zero => trivial
  | succ n =>
    by_contra hw
    obtain ⟨P,hx,hb,hP⟩ := isolate (in_ball _) (beside_bound hr) hw
    have hy : ¬P y := fun h => by have := hP _ h; omega
    have he := boundary_flux b (relative z) (indicator P)
    have ha : ∑ e, relative z e * (indicator P (b e).1 - indicator P (b e).2) = 0 := by
      refine sum_eq_zero fun e _ => ?_
      by_cases h : relative z e = 0
      · rw [h,zero_mul]
      rw [stopped ht hb e rfl h,sub_self,mul_zero]
    rw [ha] at he
    simp only [open_net hd,mul_assoc,← mul_sum,dip_sum,indicator,ite_eq_left hx,ite_eq_right hy,
      sub_zero,mul_one] at he
    cases s <;> simp [orient] at he

def crossCut (b : E → V × V) (a : E → ℤ) (d : V → ℕ) (n : ℕ) :=
  ∀ e, a e ≠ 0 → a e = 1 ∧ n ≤ d (b e).1 ∧ d (b e).2 = 0

theorem winding_walk (ht : protectedEdges b z U)
    (hd : balance (flowCharge b) z = 0) (hw : opposite a z ≠ 0)
    (hr : changes b a d) (hc : crossCut b a d (n+1)) :
    ∃ x ∈ univ, walk (ball (corners b)) (n+1) x U := by
  by_contra h
  let P (v : V) := ∃ Q : V → Prop, Q v ∧ barrier (beside b a) U Q ∧ ∀ y, Q y → d y ≤ n
  have h₀ (x : V) (hx : d x = 0) : P x := by
    have h' : ¬walk (ball (corners b)) (n+1) x U := fun he => h ⟨_,mem_univ _,he⟩
    obtain ⟨Q,hx',hQ,hd'⟩ := isolate (in_ball _) (beside_bound hr) h'
    rw [hx,zero_add] at hd'
    exact ⟨Q,hx',hQ,hd'⟩
  have h₁ (x : V) (hx : n+1 ≤ d x) : ¬P x := by
    rintro ⟨Q,hx',_,hQ⟩
    have := hQ x hx'
    omega
  have hb : barrier (beside b a) U P := by
    rintro v w ⟨Q,hv,hQ,h'⟩ hv' hw' ha
    exact ⟨Q,hQ _ _ hv hv' hw' ha,hQ,h'⟩
  have hp (e : E) : relative z e * a e =
      relative z e * (indicator P (b e).2 - indicator P (b e).1) := by
    by_cases he : relative z e = 0
    · simp [he]
    by_cases ha : a e = 0
    · rw [stopped ht hb e ha he,sub_self,ha]
    obtain ⟨ha',h₂,h₃⟩ := hc e ha
    simp [indicator,h₀ _ h₃,h₁ _ h₂,ha']
  apply hw
  rw [opposite_eq,tally]
  simp only [hp]
  have he := boundary_flux b (relative z) (fun y => -indicator P y)
  simpa only [relative_net,hd,Pi.zero_apply,sub_self,zero_mul,sum_const_zero,
    neg_sub_neg] using he.symm

end Clock.Dyson

end Phase
end Ohmic
