module

public import Ohmic.Backward

/-! Midpoint mesh, shifted endpoint charges and exact time reflection of the Ohmic action. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n K : ℕ}

def netDiff (x : Stream B n) := flux true x - flux false x

theorem reverse_signal (x : Stream B n) (t : Time B n) :
    signal (back x) t = signal x (mirror B (n+1) t) - netDiff x := by
  simp only [signal_eq,reverse_amps,netDiff]
  ring

theorem back_energy {x : Stream B n} (h : netDiff x = 0) : energy (back x) = energy x := by
  simp only [energy,mean,reverse_signal,h,sub_zero]
  exact congrArg (_ * ·) (Equiv.sum_comp (mirror B (n+1)) (fun t => (signal x t : ℝ)^2))

theorem back_shadow {x : Stream B n} (h : shadowing x K) : shadowing (back x) K := by
  intro d a
  rw [reverse_amps,reverse_flux]
  have he : (elapsed (mirror B (n+1) a):ℤ) + elapsed a = ↑(B*n) := by
    exact_mod_cast reverse_elapsed a
  convert h d (mirror B (n+1) a) using 2
  linarith only [congrArg (flux d x * ·) he]

def instant (B n : ℕ) (a : Time B n) :=
  ((a.1.val:ℝ) * ((n:ℝ)+1) + a.2.val + 1/2) * cell B n

theorem instant_time (hb : 0 < B) (n : ℕ) (a : Time B n) : instant B n a ∈ Set.Icc (0:ℝ) 1 := by
  have h₁ : (a.1.val:ℝ)+1 ≤ B := by exact_mod_cast a.1.isLt
  have h₂ : (a.2.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ a.2.isLt)
  have h := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n:ℝ)+1 by positivity)
  unfold instant cell
  constructor
  · positivity
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  linarith only [h,h₂]

theorem instant_rev (hb : 0 < B) (a : Time B n) :
    instant B n (mirror B (n+1) a) = 1 - instant B n a := by
  have hi : ((mirror B (n+1) a).1.val:ℝ) + a.1.val + 1 = B := by
    change (a.1.rev.val:ℝ) + a.1.val + 1 = B
    exact_mod_cast (show a.1.rev.val + a.1.val + 1 = B by simp [Fin.val_rev]; omega)
  have hj : ((mirror B (n+1) a).2.val:ℝ) + a.2.val = n := by
    change (a.2.rev.val:ℝ) + a.2.val = n
    exact_mod_cast (show a.2.rev.val + a.2.val = n by simp [Fin.val_rev]; omega)
  rw [eq_sub_iff_add_eq,instant,instant,← add_mul]
  unfold cell
  rw [← div_eq_mul_inv,div_eq_one_iff_eq (by positivity)]
  linarith only [congrArg (· * ((n:ℝ)+1)) hi,hj]

theorem profile_rev (w s t : ℝ) : profile w (1-s) (1-t) = profile w s t := by
  simp only [profile,response,Bath.kernel,show 1-s-(1-t) = -(s-t) by ring,abs_neg]

theorem mean_perm {I : Type} [Fintype I] (e : Equiv.Perm I) (f : I → ℝ) :
    mean (fun i => f (e i)) = mean f :=
  congrArg (_ * ·) (Equiv.sum_comp e f)

theorem action_rev (hb : 0 < B) (w C : ℝ) (z : Time B n → ℝ) :
    action w C (instant B n) (fun a => z (mirror B (n+1) a)) =
      action w C (instant B n) z := by
  let e := mirror B (n+1)
  let f (a b : Time B n) := profile w (instant B n a) (instant B n b) * (z a-z b)^2
  have hh : mean (fun i => mean (fun j => f (e i) (e j))) = mean (fun i => mean (f i)) := by
    simp only [fun i => mean_perm e (f (e i))]
    exact mean_perm e (fun i => mean (f i))
  simp only [e,f,instant_rev hb,profile_rev] at hh
  exact congrArg (_ * ·) hh

variable {E V : Type} [Fintype E]

theorem path_rev (A : E → V → ℤ) (v : V) (x : E → Stream B n) (a : Time B n) :
    path A signal v (back ∘ x) a = path A signal v x (mirror B (n+1) a) -
      ∑ e, netDiff (x e) * A e v := by
  simp only [path,Function.comp_apply,reverse_signal,sub_mul,sum_sub_distrib]

theorem bath_rev (hb : 0 < B) (A : E → V → ℤ) (w C : ℝ) (v : V) (x : E → Stream B n) :
    bath A w C (instant B n) v (back ∘ x) = bath A w C (instant B n) v x := by
  let c : ℝ := -↑(∑ e, netDiff (x e) * A e v)
  let z := fun a => (path A signal v x a : ℝ)
  have h : (fun a => (path A signal v (back ∘ x) a : ℝ)) =
      fun a => c + z (mirror B (n+1) a) := by
    funext a
    rw [path_rev,Int.cast_sub,sub_eq_add_neg,add_comm]
  rw [bath,bath,h,action_shift,action_rev hb]

end Clock

end Phase
end Ohmic
