module

public import Ohmic.Scale

/-! Mean-square estimates for a finite positive ensemble. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {A B : Type} [Fintype A] [Fintype B]

def Control (p : A → ℝ) (b : ℝ) (f g : A → ℝ) :=
  (∑ x, p x * (f x-g x)^2) ≤ (∑ x, p x)*b

theorem mean_const [Nonempty B] (c : ℝ) : mean (fun _ : B => c) = c := by
  simp [mean,Fintype.card_ne_zero]

theorem mean_square [Nonempty B] (f : B → ℝ) : mean f ^ 2 ≤ mean (fun x => f x ^ 2) := by
  have hh := mean_mono (p := fun x => 2*mean f*f x-(mean f)^2) (q:=fun x => f x^2)
    (fun x => by linarith [sq_nonneg (f x - mean f)])
  have hd (g h : B → ℝ) : mean (fun i => g i - h i) = mean g - mean h := by
    simp [mean,sum_sub_distrib,mul_sub]
  rw [hd,meanL,mean_const] at hh
  linarith

namespace Control

variable {p f g k l : A → ℝ} {a b c : ℝ}

theorem symm (h : Control p b f g) : Control p b g f := by
  simpa only [Control,show ∀ x, (g x - f x)^2 = (f x - g x)^2 from fun _ => by ring] using h

theorem mono (h : Control p a f g) (hp : ∀ i, 0 ≤ p i) (hab : a ≤ b) : Control p b f g :=
  h.trans (mul_le_mul_of_nonneg_left hab (sum_nonneg fun x _ => hp x))

theorem equiv (e : A ≃ B) {q : B → ℝ} {u v : B → ℝ} (h : Control q b u v)
    (hp : ∀ x, p x = q (e x)) (hf : ∀ x, f x = u (e x)) (hg : ∀ x, g x = v (e x)) :
    Control p b f g := by
  unfold Control at *
  rw [← e.sum_comp q,← e.sum_comp (fun x => q x * (u x - v x)^2)] at h
  simpa only [hp,hf,hg] using h

theorem triple (hp : ∀ i, 0 ≤ p i) (h : Control p a f g) (h' : Control p b g k)
    (h'' : Control p c k l) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : ∀ x y z : ℝ, (x+y+z)^2 ≤ r*x^2+s*y^2+r*z^2) :
    Control p (r*a+s*b+r*c) f l := by
  unfold Control at *
  have hh : (∑ x, p x * (f x - l x)^2) ≤
      ∑ x, (r*(p x * (f x-g x)^2)+s*(p x * (g x-k x)^2)+r*(p x * (k x-l x)^2)) := by
    refine sum_le_sum fun x _ => ?_
    have hx := he (f x-g x) (g x-k x) (k x-l x)
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at hx
    exact (mul_le_mul_of_nonneg_left hx (hp x)).trans_eq (by ring)
  simp only [sum_add_distrib,← mul_sum] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left h' hs,
    mul_le_mul_of_nonneg_left h'' hr]

theorem three (hp : ∀ i, 0 ≤ p i) (h : Control p a f g) (h' : Control p b g k)
    (h'' : Control p c k l) : Control p (3*a+3*b+3*c) f l :=
  triple hp h h' h'' 3 3 (by norm_num) (by norm_num) fun x y z => by
    linarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

theorem middle (hp : ∀ i, 0 ≤ p i) (h : Control p a f g) (h' : Control p b g k)
    (h'' : Control p c k l) : Control p (6*a+(3/2)*b+6*c) f l :=
  triple hp h h' h'' 6 (3/2) (by norm_num) (by norm_num) fun x y z => by
    linarith [sq_nonneg (2*(x+z)-y),sq_nonneg (x-z)]

theorem average [Nonempty B] (hp : ∀ i, 0 ≤ p i) {u v : B → A → ℝ}
    (h : ∀ j, Control p b (u j) (v j)) :
    Control p b (fun x => mean (fun i => u i x)) (fun x => mean (fun i => v i x)) := by
  have he (x : A) : mean (fun i => u i x) - mean (fun i => v i x) =
      mean (fun i => u i x - v i x) := by simp [mean,sum_sub_distrib,mul_sub]
  refine le_trans (b := ∑ x, p x * mean (fun i => (u i x-v i x)^2)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (mean_square _) (hp x)
  have hh := mean_mono (p := fun i => ∑ x, p x * (u i x - v i x)^2)
    (q := fun _ => (∑ x, p x)*b) h
  rw [mean_const,mean,sum_comm] at hh
  simpa only [mean,mul_sum,mul_left_comm] using hh

end Control

end Phase
end Ohmic
