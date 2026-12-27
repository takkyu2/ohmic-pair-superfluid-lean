module

public import Ohmic.LevelEdge

/-! Integrating the finite energy inequality leaves one tail occupation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

variable {x : ℝ → ℕ → ℝ} {t : ℝ}

theorem time_subset (ht : t ∈ Icc (0:ℝ) 1) : uIcc 0 t ⊆ uIcc (0:ℝ) 1 := by
  rw [uIcc_of_le ht.1,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc_right ht.2

theorem Evol.control {f g b : ℝ → ℝ} (hf : Evol f g) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ContinuousOn b (Icc 0 1)) (h : ∀ s ∈ Icc (0:ℝ) 1, g s ≤ b s) :
    f t - f 0 ≤ ∫ s in (0:ℝ)..t, b s := by
  have he := hf.1.mono (time_subset ht)
  rw [← he.integral_deriv_eq_sub]
  have hi : IntervalIntegrable b volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hb.mono (Icc_subset_Icc_right ht.2)
  refine intervalIntegral.integral_mono_ae_restrict ht.1 he.intervalIntegrable_deriv hi ?_
  filter_upwards [ae_restrict_of_ae hf.2, ae_restrict_mem measurableSet_Icc] with s hs hu
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
  exact (hs hs').deriv.le.trans (h s hs')

theorem driven.cts (hx : driven a r x) (n : ℕ) :
    ContinuousOn (fun t => weight (x t) n) (Icc 0 1) :=
  continuousOn_const.mul ((hx n).continuous.pow 2)

theorem driven.energy (hx : driven a r x) (n : ℕ) :
    Evol (fun t => mass (x t) n) (fun t => -2*a * work (r t) (x t) n) := by
  induction n with
  | zero => simpa [mass,work] using Evol.const 0
  | succ n ih =>
    have he (t) : mass (x t) (n+1) = mass (x t) n +
        n.factorial * (x t n * x t n) := by rw [mass,mass,Finset.sum_range_succ,weight,sq]
    simp only [he]
    apply (ih.add (((hx n).mul (hx n)).scale (n.factorial:ℝ))).change
    intro t _
    unfold work
    rw [Finset.sum_range_succ]
    ring

theorem driven.finite (hx : driven a r x) (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    mass (x t) (n+1) - mass (x 0) (n+1) ≤
      (2*a*(n+1:ℝ)) * ∫ s in (0:ℝ)..t, weight (x s) (n+1) := by
  rw [← intervalIntegral.integral_const_mul]
  refine (hx.energy (n+1)).control ht (continuousOn_const.mul (hx.cts _)) fun s _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (work_bound (r s) (x s) n) ha.le]

end Ohmic.Level
