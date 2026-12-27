module

public import Ohmic.PowerLaw

/-! Monotone quadrature for a finite coherent superposition. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

namespace Laplace

open Real

variable {b d s t x : ℝ}

def tick (h : ℝ) (i : ℕ) := ((i:ℝ)+1)*h

def rect (h : ℝ) (n : ℕ) (f : ℝ → ℝ) := h * ∑ i ∈ Finset.range n, f (tick h i)

def I (b h : ℝ) (n : ℕ) := rect h n (weight b)

def J (b h : ℝ) (n : ℕ) :=
  rect h n fun x => rect h n fun y => weight b (x+y)

def J0 (b : ℝ) := 1 / ((b-1)*(b-2))

variable {h : ℝ} {F f : ℝ → ℝ}

theorem tick_nn (hh : 0 ≤ h) (i : ℕ) : 0 ≤ tick h i := by unfold tick; positivity

theorem strip (ht : 0 ≤ t) (hs : t ≤ s)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (-f x) x)
    (hf : AntitoneOn f (Ici 0)) :
    (s-t)*f s ≤ F t - F s ∧ F t - F s ≤ (s-t)*f t := by
  constructor
  · have e := increasing (g := fun x => -(F x + x * f s)) hs (by
      intro x hx
      refine ⟨_,((hF x (ht.trans hx.1)).add ((hasDerivAt_id' x).mul_const (f s))).neg,?_⟩
      linarith [hf (mem_Ici.mpr (ht.trans hx.1)) (mem_Ici.mpr (ht.trans hs)) hx.2])
    linarith
  · have e := increasing (g := fun x => F x + x * f t) hs (by
      intro x hx
      refine ⟨_,(hF x (ht.trans hx.1)).add ((hasDerivAt_id' x).mul_const (f t)),?_⟩
      linarith [hf (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hx.1)) hx.1])
    linarith

theorem grid_bracket (ht : 0 ≤ t) (hh : 0 ≤ h) (n : ℕ)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (-f x) x)
    (hf : AntitoneOn f (Ici 0)) :
    rect h n (fun x => f (t+x)) ≤ F t - F (t+n*h) ∧
    F t - F (t+n*h) ≤ rect h n (fun x => f (t+x)) + h*(f t - f (t+n*h)) := by
  induction n with
  | zero => simp [rect]
  | succ n ih =>
    have ha := strip (t := t+n*h) (by positivity)
      (le_add_of_nonneg_right hh) hF hf
    rw [add_sub_cancel_left] at ha
    have he : rect h (n+1) (fun x => f (t+x)) =
        rect h n (fun x => f (t+x)) + h * f (t+n*h+h) := by
      simp [rect,Finset.sum_range_succ,tick,add_mul,add_assoc,mul_add]
    rw [he,Nat.cast_succ,add_mul,one_mul,← add_assoc t]
    constructor <;> linarith [ih.1,ih.2,ha.1,ha.2]

theorem rect_le (ht : 0 ≤ t) (hh : 0 ≤ h) (n : ℕ)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (-f x) x)
    (hf : AntitoneOn f (Ici 0)) (h0 : ∀ x, 0 ≤ x → 0 ≤ F x) :
    rect h n (fun x => f (t+x)) ≤ F t :=
  (grid_bracket ht hh n hF hf).1.trans (sub_le_self _ (h0 _ (by positivity)))

theorem rect_mono (hh : 0 ≤ h) (n : ℕ) {f g : ℝ → ℝ}
    (hle : ∀ x, 0 ≤ x → f x ≤ g x) : rect h n f ≤ rect h n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hle _ (tick_nn hh i)) hh

theorem I_lower (hb : 1 < b) (hh : 0 ≤ h) (n : ℕ) :
    1/(b-1) - first b (n*h) - h ≤ I b h n := by
  have e := (grid_bracket (t := 0) le_rfl hh n (fun _ => first_deriv hb)
    (weight_anti (by linarith : 0 ≤ b))).2
  have h0 : first b 0 = 1/(b-1) := by simp [first]
  simp only [zero_add,h0,weight_zero] at e
  unfold I
  linarith [mul_nonneg hh (weight_pos b (n*h)).le]

theorem J_bound (hb : 2 < b) (hh : 0 ≤ h) (n : ℕ) :
    J b h n ≤ J0 b := by
  have hb' : 1 < b := by linarith
  have hm : AntitoneOn (first b) (Ici 0) := fun _ hx _ hy hxy =>
    div_le_div_of_nonneg_right (weight_anti (by linarith : 0 ≤ b-1) hx hy hxy) (by linarith)
  have e := rect_le (t := 0) le_rfl hh n (fun _ => second_deriv hb) hm
    (fun x _ => (second_pos hb x).le)
  simp only [zero_add] at e
  refine le_trans (rect_mono hh n (g := first b) fun x hx =>
    rect_le hx hh n (fun _ => first_deriv hb') (weight_anti (by linarith))
      (fun y _ => (first_pos hb' y).le)) (e.trans_eq ?_)
  simp [second,J0,div_eq_mul_inv,mul_comm]

theorem slope_le (hb : 0 < b) (hh : 0 ≤ h) (n : ℕ) (ht : 0 ≤ t) :
    rect h n (fun x => b * weight (b+1) (t+x)) ≤ weight b t :=
  rect_le (f := fun x => b * weight (b+1) x) ht hh n (fun _ => weight_deriv b)
    (fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (weight_anti (by positivity) hx hy hxy) hb.le)
    (fun _ _ => (weight_pos ..).le)

end Laplace

end Fock
end Ohmic
