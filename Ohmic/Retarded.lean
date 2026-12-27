module

public import Ohmic.Elements

/-! The full Ohmic spectral mixture passes to continuous time without a frequency discretization. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory
open Set (Ico Ioi)

variable {w C : ℝ} {B n k : ℕ} [NeZero B] {u : Fin k → ℝ}

theorem profile_converges (hw : 0 < w) (hw' : w < 1) (B : ℕ) [NeZero B] {s t : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => profile w (instant B (n+1) (observer B n s))
      (instant B (n+1) (observer B n t))) atTop (𝓝 (profile w s t)) := by
  let x (n : ℕ) (z : ℝ) := instant B (n+1) (observer B n z)
  refine tendsto_integral_of_dominated_convergence
    (fun a => w⁻¹ * Real.exp ((-(w⁻¹)+1)*a))
    (fun n => (response_meas w (x n s) (x n t)).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (upperRate hw hw') 0).const_mul (w⁻¹)) (fun n => ?_) ?_
  · filter_upwards [envelopes hw (instant_time (NeZero.pos B) _ (observer B n s))
      (instant_time (NeZero.pos B) _ (observer B n t))] with a ha
    rw [Real.norm_of_nonneg (le_trans (by positivity) ha.1)]
    exact ha.2
  refine .of_forall fun a => ?_
  have he := ((sample_time B hs).sub (sample_time B ht)).abs
  exact Tendsto.const_mul _ (((he.const_mul (-a)).rexp.add
    (((tendsto_const_nhds (x:=1)).sub he).const_mul (-a)).rexp).div_const (Bath.norm a))

theorem finite_abs {I : Type} [Fintype I] (f : I → ℝ) :
    ∃ R : ℝ, ∀ i, |f i| ≤ R :=
  ⟨∑ i, |f i|,fun i => single_le_sum (f:=fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ i)⟩

def retarded (w C : ℝ) (u : Fin k → ℝ) (z : Finset (Fin k) → ℝ) :=
  C^2 / 2 * ∫ s, ∫ t, profile w s t * (z (older u s) - z (older u t))^2 ∂unitTime ∂unitTime

theorem action_converges (hw : 0 < w) (hw' : w < 1) (hu : properTimes u)
    (C : ℝ) (B : ℕ) [NeZero B] (z : Finset (Fin k) → ℝ) :
    Tendsto (fun n => action w C (instant B (n+1)) (fun a => z (seen (ticks B n u) a)))
      atTop (𝓝 (retarded w C u z)) := by
  obtain ⟨R,hR⟩ := finite_abs (fun p : Finset (Fin k) × Finset (Fin k) =>
    (z p.1 - z p.2)^2)
  refine Tendsto.const_mul (C^2 / 2) (avg2_converges (B:=B) (R:=1/(1-w)*R)
    (a:=fun n a b => profile w (instant B (n+1) a) (instant B (n+1) b) *
      (z (seen (ticks B n u) a) - z (seen (ticks B n u) b))^2) (fun n i j => ?_) ?_)
  · have he := profile_bound hw hw' (instant_time (NeZero.pos B) _ i)
      (instant_time (NeZero.pos B) _ j)
    rw [abs_mul,abs_of_nonneg (le_trans (by positivity) he.1)]
    exact mul_le_mul he.2 (hR (_, _)) (abs_nonneg _) (by have := sub_pos.mpr hw'; positivity)
  filter_upwards [unit_ae,seen_ae hu B] with s hs h₁
  filter_upwards [unit_ae,seen_ae hu B] with t ht h₂
  refine ((profile_converges hw hw' B hs ht).mul_const
    ((z (older u s) - z (older u t))^2)).congr' ?_
  filter_upwards [h₁,h₂] with n hn hn'
  simp only [hn,hn']

end Clock.Dyson

end Phase
end Ohmic
