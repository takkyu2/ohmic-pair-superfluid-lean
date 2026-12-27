module

public import Ohmic.Response

/-! Temporal reflection reverses both time and hopping direction. The charge has an endpoint shift. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n : ℕ}

def reflect (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

def mirror (B n : ℕ) : Equiv.Perm (Stamp B n) := (reflect B).prodCongr (reflect n)

def turn (m : Mark) : Mark := (m.1,!m.2)

def back (x : Stream B n) (b : Fin B) (i : Fin n) := (x b.rev i.rev).map turn

theorem back_twice (x : Stream B n) : back (back x) = x := by
  funext b i
  simp only [back,Fin.rev_rev]
  rcases x b i with _|⟨a,c⟩ <;> simp [turn]

def reverse (B n : ℕ) : Equiv.Perm (Stream B n) :=
  ⟨back,back,back_twice,back_twice⟩

theorem reverse_rank (z : Stamp B n) : rank (mirror B n z) + rank z + 1 = B*n := by
  change z.1.rev.val*n + z.2.rev.val + (z.1.val*n + z.2.val) + 1 = _
  have hi : z.1.rev.val + z.1.val + 1 = B := by simp [Fin.val_rev]; omega
  have hj : z.2.rev.val + z.2.val + 1 = n := by simp [Fin.val_rev]; omega
  linarith only [congrArg (· * n) hi,hj]

theorem reverse_elapsed (z : Time B n) :
    elapsed (mirror B (n+1) z) + elapsed z = B*n := by
  change z.1.rev.val*n + z.2.rev.val + (z.1.val*n + z.2.val) = _
  have hi : z.1.rev.val + z.1.val + 1 = B := by simp [Fin.val_rev]; omega
  have hj : z.2.rev.val + z.2.val = n := by simp [Fin.val_rev]; omega
  linarith only [congrArg (· * n) hi,hj]

theorem turn_hop (s : Bool) (m : Slot) :
    markCharge (hop s) (m.map turn) = -markCharge (hop s) m := by
  cases s <;> rcases m with _ | ⟨_|_,_|_⟩ <;> decide

theorem turn_diff (m : Slot) :
    markCharge diff (m.map turn) = -markCharge diff m := by
  rcases m with _ | ⟨_|_,_|_⟩ <;> decide

theorem reverse_marks (x : Stream B n) (b : Fin B) : marks (back x b) = marks (x b.rev) := by
  conv_lhs => rw [marks,← Equiv.sum_comp (reflect n)]
  exact sum_congr rfl fun i _ => by
    simp only [back,reflect,Equiv.coe_fn_mk,Fin.rev_rev,deg]
    cases x b.rev i <;> rfl

theorem reverse_visits (x : Stream B n) : visits (back x) = visits x := by
  change ∑ b, marks (back x b) = ∑ b, marks (x b)
  simp only [reverse_marks]
  exact Equiv.sum_comp (reflect B) (fun b => marks (x b))

theorem reverse_pair (x : Stream B n) (hx : paired x) : paired (back x) := by
  intro b
  refine ⟨(reverse_marks x b).le.trans (hx _).1,?_⟩
  rw [neutral,total,← Equiv.sum_comp (reflect n)]
  simp only [reflect,Equiv.coe_fn_mk,back,Fin.rev_rev,turn_diff,sum_neg_distrib]
  exact neg_eq_zero.mpr (hx b.rev).2

theorem flux_flat (s : Bool) (x : Stream B n) :
    flux s x = ∑ i : Stamp B n, markCharge (hop s) (x i.1 i.2) := by
  simp only [flux,total,Fintype.sum_prod_type]

theorem reverse_flux (s : Bool) (x : Stream B n) : flux s (back x) = -flux s x := by
  rw [flux_flat,flux_flat,← Equiv.sum_comp (mirror B n)]
  simp only [mirror,reflect,Equiv.prodCongr_apply,Prod.map,Equiv.coe_fn_mk,back,Fin.rev_rev,turn_hop,
    sum_neg_distrib]

theorem reverse_amps (s : Bool) (x : Stream B n) (t : Time B n) :
    amps s (back x) t = amps s x (mirror B (n+1) t) - flux s x := by
  rw [amps,amps,cursor_flat,cursor_flat,flux_flat,← Equiv.sum_comp (mirror B n),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : rank (mirror B n i) < elapsed t ↔ ¬ rank i < elapsed (mirror B (n+1) t) := by
    have := reverse_rank i
    have := reverse_elapsed t
    omega
  by_cases hi : rank i < elapsed (mirror B (n+1) t)
  · rw [ite_eq_right (mt he.mp (not_not.mpr hi)),ite_eq_left hi,sub_self]
  rw [ite_eq_left (he.mpr hi),ite_eq_right hi,zero_sub]
  simp only [mirror,reflect,Equiv.prodCongr_apply,Prod.map,Equiv.coe_fn_mk,back,Fin.rev_rev,turn_hop]

end Clock

end Phase
end Ohmic
