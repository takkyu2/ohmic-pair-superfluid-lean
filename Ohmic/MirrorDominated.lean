module

public import Ohmic.MirrorValue
public import Ohmic.MirrorRegular

/-! Dominated convergence on the product of the two Poisson line spaces. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)
variable {x y : Line V M}
variable [Fintype V] (D E : Data V M)

def major (β : ℝ) := ceiling s ρ u β M * (envelope D * envelope E)

variable [∀ v, IsFiniteMeasure (ρ v)]

theorem integrand_le (hβ : 0 ≤ β) [NeZero n] (m : Duo V M) (a b : Tape V n) :
    |integrand s ρ u D E β m a b| ≤ major s ρ u D E β := by
  rw [integrand,abs_mul]
  refine mul_le_mul (mass_le s ρ u hβ _) ?_ (abs_nonneg _) (Real.exp_pos _).le
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul (entry_le D n m.1 a) (entry_le E n m.2 b) (norm_nonneg _) (Real.exp_pos _).le

theorem pair_le (hβ : 0 ≤ β) [NeZero n] (m : Duo V M) (p : Line V M × Line V M) :
    ‖sampledPair s ρ u D E β n m p‖ ≤ major s ρ u D E β := by
  have h : 0 ≤ major s ρ u D E β := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [Real.norm_eq_abs]
  unfold sampledPair pairScan scan sampled
  split_ifs <;> first | exact integrand_le s ρ u D E hβ m _ _ | rwa [abs_zero]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem pair_limit (hβ : 0 ≤ β) (N : ℕ) (m : Duo V M) (hm : allowed N m)
    (hx : regular x) (hy : regular y) :
    Tendsto (fun n => sampledPair s ρ u D E β (n+1) m (x,y)) atTop
      (𝓝 (block s ρ u D E β N m (x,y))) := by
  by_cases h : starts (x,y) = m
  · subst m
    rw [block,ite_eq_left rfl]
    refine (product_limit s ρ u D E hβ N hx hy hm).congr' ?_
    filter_upwards [sorted_ev hx,sorted_ev hy] with n ha hb
    simp [sampledPair,pairScan,scan,sampled,ha.1,hb.1,starts,tape]
  rw [block,ite_eq_right h]
  refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
  by_cases h₁ : x.1.start = m.1
  · have h₂ : y.1.start ≠ m.2 := fun he => h (Prod.ext h₁ he)
    simp [sampledPair,pairScan,scan,sampled,h₁,h₂]
  simp [sampledPair,pairScan,scan,h₁]

theorem diagonal_limit (hβ : 0 ≤ β) (N : ℕ) (m : Duo V M) (hm : allowed N m) :
    Tendsto (fun n => slice s ρ u D E β (n+1) m) atTop
      (𝓝 (∫ p, block s ρ u D E β N m p ∂(law D).prod (law E))) := by
  simp_rw [slice_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => major s ρ u D E β)
    (fun _ => (pairScan_bm ..).meas.aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun p => pair_le s ρ u D E hβ m p) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (path_regular (V:=V) (M:=M) (rate M D.β D.t)),Measure.quasiMeasurePreserving_snd.ae
    (path_regular (V:=V) (M:=M) (rate M E.β E.t))] with p hp hq
  exact pair_limit s ρ u D E hβ N m hm hp hq

end Ohmic.Mirror
