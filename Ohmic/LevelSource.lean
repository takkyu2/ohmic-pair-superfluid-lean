module

public import Ohmic.LevelEvol

/-! Three scalar coefficients driven by the occupation history. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

def heat (a t : ℝ) := exp (-a*t)

def past (a : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  -a * (heat a t * ∫ s in (0:ℝ)..t, exp (a*s) * r s)

def start (a : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  -a * ∫ s in (0:ℝ)..t, heat a s * r s

def scalar (a : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  -a * ∫ s in (0:ℝ)..t, r s * (r s + past a r s)

theorem heat_evol (a : ℝ) : Evol (heat a) (fun t => -a * heat a t) := by
  apply ((Evol.identity.scale (-a)).exponential).change
  intro t _
  unfold heat
  ring

theorem heat_cont (a : ℝ) : Continuous (heat a) := by unfold heat; fun_prop

theorem interval {f : ℝ → ℝ} (hf : BM f) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hf.int _)

theorem past_evol (a : ℝ) (hr : BM r) :
    Evol (past a r) (fun t => -a*(past a r t + r t)) := by
  have hi : IntervalIntegrable (fun s => exp (a*s)*r s) volume 0 1 :=
    (interval hr).continuousOn_mul (by fun_prop)
  apply (((heat_evol a).mul (Evol.integral hi)).scale (-a)).change
  intro t _
  have he : heat a t * exp (a*t) = 1 := by rw [heat, ← exp_add]; simp
  unfold past
  linear_combination -a * r t * he

theorem start_evol (a : ℝ) (hr : BM r) :
    Evol (start a r) (fun t => -a*(heat a t*r t)) :=
  (Evol.integral ((interval hr).continuousOn_mul (heat_cont a).continuousOn)).scale _

theorem scalar_int (a : ℝ) (hr : BM r) :
    IntervalIntegrable (fun s => r s * (r s + past a r s)) volume 0 1 := by
  simp only [mul_add]
  exact (interval (hr.mul hr)).add
    ((interval hr).mul_continuousOn (past_evol a hr).1.continuousOn)

theorem scalar_evol (a : ℝ) (hr : BM r) :
    Evol (scalar a r) (fun t => -a*(r t * (r t + past a r t))) :=
  (Evol.integral (scalar_int a hr)).scale _

end Ohmic.Level
