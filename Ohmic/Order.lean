module

public import Ohmic.Positive

/-! Order bounds for the exponential series and integrals of positive kernels. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {X Y : Type}

theorem br_integral [MeasurableSpace Y] {μ : Measure Y} {K : Y → Ker X}
    (hi : ∀ x y, Integrable (fun t => K t x y) μ) (v w : Vec X) :
    br (fun x y => ∫ t, K t x y ∂μ) v w = ∫ t, br (K t) v w ∂μ := by
  simp only [br_expand]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _
    fun y _ => ((hi x y).const_mul (w y)).const_mul (v x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ fun y _ => ((hi x y).const_mul (w y)).const_mul (v x)]
  simp only [integral_const_mul]

namespace PSD

variable {K L : Ker X}

theorem integral [MeasurableSpace Y] {μ : Measure Y} {A : Y → Ker X}
    (h : ∀ᵐ t ∂μ, PSD (A t)) (hi : ∀ x y, Integrable (fun t => A t x y) μ) :
    PSD (fun x y => ∫ t, A t x y ∂μ) := by
  refine ⟨fun x y => integral_congr_ae (h.mono fun _ ht => ht.symm x y), fun v => ?_⟩
  rw [br_integral hi]
  exact integral_nonneg_of_ae (h.mono fun _ ht => ht.nn v)

theorem exp_err (h : PSD K) :
    PSD (fun x y => K x y * Real.exp (K x y) - (Real.exp (K x y) - 1)) := by
  let a (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹ - ((n+1).factorial : ℝ)⁻¹
  have hn (n : ℕ) : 0 ≤ a n := by
    apply sub_nonneg.mpr
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  refine series (A := fun n x y => a n * K x y ^ (n+1))
    (fun n => (h.pow _).scale (hn n)) ?_
  intro x y
  have he := NormedSpace.expSeries_div_hasSum_exp (K x y)
  rw [← Real.exp_eq_exp_ℝ] at he
  have hs := (he.mul_left (K x y)).sub ((hasSum_nat_add_iff' 1).mpr he)
  simpa [a,sub_mul,mul_sub,pow_succ,div_eq_inv_mul,mul_left_comm,mul_assoc,mul_comm] using hs

theorem exp_mono (h : PSD L) (g : PSD (fun x y => K x y - L x y)) :
    PSD (fun x y => Real.exp (K x y) - Real.exp (L x y)) := by
  have e (x y : X) : Real.exp (L x y) * (Real.exp (K x y - L x y) - 1) =
      Real.exp (K x y) - Real.exp (L x y) := by
    rw [mul_sub,← Real.exp_add,add_sub_cancel,mul_one]
  simpa only [e] using h.exp.mul g.exp_sub_one

theorem exp_bound {H : Ker X} (h : PSD L) (g : PSD (fun x y => K x y - L x y))
    (hh : PSD (fun x y => H x y - (K x y - L x y))) :
    PSD (fun x y => H x y * Real.exp (K x y) - (Real.exp (K x y) - Real.exp (L x y))) := by
  have hk : PSD K := by simpa using g.add h
  have hb := (hh.mul hk.exp).add (h.exp.mul g.exp_err)
  convert hb using 1
  funext x y
  rw [Real.exp_sub]
  field_simp
  ring

theorem br_le (g : PSD (fun x y => K x y - L x y)) (v : Vec X) :
    br L v v ≤ br K v v := by
  have h := g.nn v
  rwa [br_minus,sub_nonneg] at h

end PSD

end Fock
end Ohmic
