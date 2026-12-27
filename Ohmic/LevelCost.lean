module

public import Ohmic.LevelSplit

/-! Combining the time-ordered contribution with the winding around the thermal circle. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {a : ℝ} {r : ℝ → ℝ}

def cross (a : ℝ) (r : ℝ → ℝ) :=
  ∫ p, kernel a p.1 p.2 * (r p.1 * r p.2) ∂times

theorem wave_integral (a : ℝ) (hr : BM r) :
    (∫ p, Bath.wave a |p.1-p.2| * (r p.1 * r p.2) ∂times) =
      (1-heat a 1)*(2 * ∫ p, triangle (earlier a r) (later a r) p ∂times) +
      heat a 1*(2 * ∫ p, link (earlier a r) (later a r) p ∂times) := by
  have ht := triangle_int (earlier_int a hr) (later_int a hr)
  have hl := link_int (earlier_int a hr) (later_int a hr)
  rw [← sym_value ht,← sym_value hl,← integral_const_mul,← integral_const_mul,
    ← integral_add ((sym_int ht).const_mul _) ((sym_int hl).const_mul _)]
  exact integral_congr_ae (times_ne.mono fun _ hp => profile_eq a r hp)

theorem cross_norm (a : ℝ) (r : ℝ → ℝ) :
    cross a r = (∫ p, Bath.wave a |p.1-p.2| * (r p.1 * r p.2) ∂times) / Bath.norm a := by
  simp only [cross,kernel,div_mul_eq_mul_div,integral_div]

theorem returns (a : ℝ) (r : ℝ → ℝ) :
    start a r 1 * past a r 1 =
      a^2 * heat a 1 * ∫ p, link (earlier a r) (later a r) p ∂times := by
  unfold link times
  rw [integral_prod_mul,start,past,time_integral,time_integral]
  unfold earlier later
  ring

theorem expense (a : ℝ) (hr : BM r) :
    scalar a r 1 = -a * (∫ t, r t ^ 2 ∂unitTime) +
      a^2 * ∫ p, triangle (earlier a r) (later a r) p ∂times := by
  have he (t) : r t * (r t + past a r t) =
      r t*r t + r t * past a r t := mul_add ..
  have hu := time_int ((interval hr).mul_continuousOn (past_evol a hr).1.continuousOn)
  rw [scalar,time_integral]
  simp only [he]
  rw [integral_add ((hr.mul hr).int _) hu,triangle_formula (earlier_int a hr) (later_int a hr)]
  have hh (t) : r t * past a r t =
      -a * (earlier a r t * ∫ s in (0:ℝ)..t, later a r s) := by
    unfold past earlier later
    ring
  simp only [hh,integral_const_mul,sq]
  ring

theorem cost (ha : 0 < a) (hr : BM r) :
    scalar a r 1 + start a r 1 * past a r 1 / (1-heat a 1) =
      -a * ((∫ t, r t ^ 2 ∂unitTime) - cross a r) := by
  have hq : 0 < 1-heat a 1 := sub_pos.mpr (by rw [heat,exp_lt_one_iff];linarith)
  rw [expense a hr,returns,cross_norm,wave_integral a hr,norm_formula ha,
    show exp (-a) = heat a 1 by simp [heat]]
  field_simp
  ring

end Ohmic.Level
