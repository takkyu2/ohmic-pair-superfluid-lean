module

public import Ohmic.Deficit

/-! Improved rational displacement bound from a finite harmonic sum. -/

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

def poly (n : ℕ) (y : ℝ) :=
  ∑ k ∈ Finset.range n, y^(k+1) / ((k:ℝ)+1)

theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly n) (∑ k ∈ Finset.range n, x^k) x := by
  induction n with
  | zero => unfold poly; simpa using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have he : poly (n+1) = fun x => poly n x + x^(n+1)/((n:ℝ)+1) := by
      funext y; simp only [poly,Finset.sum_range_succ]
    rw [he,Finset.sum_range_succ]
    have h := (hasDerivAt_pow (n+1) x).div_const ((n:ℝ)+1)
    simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_div_cancel_left₀ _ (by positivity :
      (n:ℝ)+1 ≠ 0)] at h
    exact ih.add h

theorem poly_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : poly n x ≤ poly n 1 :=
  Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)

theorem lower_approx (n : ℕ) (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ n) :
    log (n/d) - poly n 1 ≤ R d 0 := by
  let t := (n:ℝ)/d-1
  have ht : 0 ≤ t := sub_nonneg.mpr ((one_le_div hd).mpr hd')
  let X := fun s : ℝ => 1-(1+s)*d/n
  have hn' : 0 < (n:ℝ) := by positivity
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) : X s ∈ Icc (0:ℝ) 1 := by
    have hs' := hs.1
    have h : 1+s ≤ (n:ℝ)/d := by unfold t at hs; linarith [hs.2]
    exact ⟨sub_nonneg.mpr ((div_le_one hn').mpr ((le_div_iff₀ hd).mp h)),
      sub_le_self _ (by positivity)⟩
  have h : 0 ≤ loss d t - (log (1+t) + poly n (X t)) + poly n (X 0) := by
    have h1 := increasing (g := fun s => loss d s - (log (1+s) + poly n (X s))) ht (by
      intro s hs
      have hdX : HasDerivAt X (-(d/(n:ℝ))) s := by
        simpa [X] using ((((hasDerivAt_id' s).const_add 1).mul_const d).div_const
          (n:ℝ)).const_sub 1
      refine ⟨_,(deriv_loss hd.le hs.1).sub ((log_deriv hs.1).add
        ((poly_deriv n (X s)).comp s hdX)),?_⟩
      have he : (X s)^n ≤ decay s d := by
        have ha := pow_le_pow_left₀ (hx s hs).1 (show X s ≤ exp (-((1+s)*d/n)) by
          unfold X; linarith [Real.add_one_le_exp (-((1+s)*d/n))]) n
        apply ha.trans_eq
        rw [← exp_nat_mul,decay]
        congr 1
        field_simp
      have hh := geom_sum_mul (X s) n
      have hss : 0 < 1+s := by linarith [hs.1]
      rw [tail_eq hs.1,sub_nonneg]
      have hx' : X s - 1 = -((1+s)*d/n) := by unfold X;ring
      rw [hx'] at hh
      rw [← mul_le_mul_iff_left₀ hss,div_mul_cancel₀ _ hss.ne']
      apply le_trans _ he
      rw [add_mul,div_mul_cancel₀ _ hss.ne']
      have hy : -(d/(n:ℝ)) * (1+s) = -((1+s)*d/n) := by ring
      rw [mul_assoc,hy]
      linarith)
    rw [loss_zero,add_zero,Real.log_one] at h1
    linarith
  have h2 := poly_le n (hx 0 (left_mem_Icc.mpr ht))
  have h3 : 1+t = (n:ℝ)/d := by unfold t; ring
  have h4 : X t = 0 := by unfold X; rw [h3];field_simp;ring
  have h5 : poly n 0 = 0 := by simp [poly]
  rw [h3,h4,h5,← R_loss hd ht] at h
  linarith [R_nn hd ht]

theorem harmonic_thirty : poly 30 1 ≤ 4 := by
  norm_num [poly,Finset.sum_range_succ]

theorem q_fine (hb : 0 ≤ b) (hd : 0 < d) (hd' : d ≤ 30) :
    q b d ≤ ((91/50)*d)^b := by
  have h := lower_approx 30 (by decide) hd (by exact_mod_cast hd')
  norm_num only [Nat.cast_ofNat] at h
  have he : exp 4 ≤ (91/50)*30 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4).trans (by norm_num)
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [log_exp,log_mul (by norm_num) (by norm_num)] at hl
  rw [log_div (by norm_num) hd.ne'] at h
  rw [q,rpow_def_of_pos (by positivity),exp_le_exp,log_mul (by norm_num) hd.ne',
    mul_comm (log _ + _),← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith [harmonic_thirty]) hb

end Laplace

end Fock
end Ohmic
