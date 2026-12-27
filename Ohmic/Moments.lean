module

public import Ohmic.Deficit

/-! The two inverse-moment estimates from a differential inequality, without a Poisson limit. -/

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

def crude (b : ℝ) := (b+1)/(b-1)

def sharp (b d : ℝ) := 1/(b-1) + b*(b+1)*d/((b-1)*(b-2))

theorem compare (hb : 0 ≤ b) (hd : 0 < d) (ht : 0 ≤ t)
    (F X m : ℝ → ℝ) (hx0 : X 0 = 0)
    (hx : ∀ s, 0 ≤ s → 0 ≤ X s) (hf : ∀ s, 0 ≤ s → 0 ≤ F s)
    (hm : ∀ s, 0 ≤ s → 0 ≤ m s)
    (hF : ∀ s, 0 ≤ s → HasDerivAt F (-(m s * weight b s)) s)
    (hX : ∀ s, 0 ≤ s → HasDerivAt X (d * X s - (1 - m s * damp b d s)) s) :
    (∫ s in (0:ℝ)..t, G b d s) ≤ F 0 := by
  have hg := below (g := fun s => -(F s + X s * G b d s)) ht
    ((G_cont b hd).mono Icc_subset_Ici_self) (by
      intro s hs
      refine ⟨_,((hF s hs.1).add ((hX s hs.1).mul (G_deriv hd hs.1 b))).neg,?_⟩
      linarith [mul_le_mul_of_nonneg_left (G_gap hb hd hs.1) (hx s hs.1),
        mul_le_mul_of_nonneg_left (G_weight hb hd hs.1) (hm s hs.1)])
  rw [hx0,zero_mul,add_zero] at hg
  linarith [hf t ht,mul_nonneg (hx t ht) (G_nn hb hd ht)]

theorem coarse_bound (hb : 1 < b) (hd : 0 < d) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, G b d s) ≤ crude b := by
  have hb' : 0 < b := by linarith
  let X := fun s => (1 - damp b d s)/d
  let F := fun s => (b+1) * first b s
  have h0 : F 0 = crude b := by simp [F,first,crude,← mul_div_assoc]
  rw [← h0]
  apply compare hb'.le hd ht F X (fun _ => b+1)
  · simp [X,damp]
  · intro s hs
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))) hd.le
  · intro s _
    exact mul_nonneg (by positivity) (first_pos hb s).le
  · intros; positivity
  · intro s hs
    simpa using (first_deriv hb hs).const_mul (b+1)
  · intro s _
    convert ((damp_deriv b d s).const_sub 1).div_const d using 1
    unfold X
    field_simp
    ring

theorem fine_bound (hb : 2 < b) (hd : 0 < d) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, G b d s) ≤ sharp b d := by
  have hb' : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  let c := b*(b+1)*d
  have hc : 0 < c := by unfold c; positivity
  let F := fun s => first b s + c * moment b s
  let X := fun s => (1 - (1+b*d*s)*damp b d s)/d
  have h0 : F 0 = sharp b d := by
    simp only [F,first,moment,second,weight_zero,zero_mul,zero_add,sharp,c, div_eq_mul_inv,mul_inv]
    ring
  rw [← h0]
  apply compare hb0.le hd ht F X (fun s => 1+c*s)
  · simp [X,damp]
  · intro s _
    have he : (1+b*d*s)*damp b d s ≤ 1 := by
      rw [damp,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul,add_comm]
      exact add_one_le_exp _
    exact div_nonneg (sub_nonneg.mpr he) hd.le
  · intro s hs
    exact add_nonneg (first_pos hb' _).le (mul_nonneg hc.le
      (add_nonneg (mul_nonneg hs (first_pos hb' _).le) (second_pos hb _).le))
  · intro s hs; positivity
  · intro s hs
    convert (first_deriv hb' hs).add ((moment_deriv hb hs).const_mul c) using 1
    ring
  · intro s _
    convert (((((hasDerivAt_id' s).const_mul (b*d)).const_add 1).mul
      (damp_deriv b d s)).const_sub 1).div_const d using 1
    simp only [X,c]
    field_simp
    ring

end Laplace

end Fock
end Ohmic
