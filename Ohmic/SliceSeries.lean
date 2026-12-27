module

public import Ohmic.SliceTerm
public import Ohmic.SliceLower

/-! Pass to the full series using a uniform Poisson majorant, then take the dyadic subsequence. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

open Phase.Clock.Dyson (cubeTime)

def majorant (k : ℕ) :=
  (rate M D.β D.t * Fintype.card (V × V) : ℝ)^k / k.factorial * envelope D

theorem major_summable : Summable (majorant D) :=
  (Real.summable_pow_div_factorial _).mul_right _

theorem term_bound (n : ℕ) [NeZero n] (m : State V M) (k : ℕ) :
    ‖sampledTerm D n m k‖ ≤ majorant D k := by
  have hi (l : Fin k → V × V) :
      ‖∫ u, sampling (diagWeight D n m) l u ∂cubeTime k‖ ≤ envelope D := by
    simpa using norm_integral_le_of_norm_le_const (μ:=cubeTime k)
      (f:=sampling (diagWeight D n m) l) (.of_forall fun u => sample_le ..)
  have hr := rate_pos M D.β D.t
  rw [sampledTerm,norm_mul,Real.norm_of_nonneg (show 0 ≤ rate M D.β D.t ^ k / (k.factorial:ℝ)
    by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun l _ => hi l))
    (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    majorant,mul_pow]
  ring

theorem sum_limit (m : State V M) :
    Tendsto (fun n => ((step D (n+1) ^ (n+1)) m m).re) atTop
      (𝓝 (∑' k, continuousTerm D m k)) := by
  have h := tendsto_tsum_of_dominated_convergence (major_summable D) (term_limit D m)
    (.of_forall fun n k => term_bound D (n+1) m k)
  simpa only [fun n => (expansion D (n+1) m).tsum_eq] using h

theorem term_summable (m : State V M) : Summable (continuousTerm D m) := by
  apply (major_summable D).of_norm_bounded
  intro k
  exact le_of_tendsto (term_limit D m k).norm (.of_forall fun n => term_bound D (n+1) m k)

theorem lower (ht : ∀ e, D.t e.swap = D.t e) (ha : ∀ e, D.a e.swap = -D.a e) (m : State V M) :
    Real.exp (-(D.β * D.U m)) ≤ ∑' k, continuousTerm D m k := by
  have hp : Tendsto (fun k : ℕ => 2^k - 1 : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => Nat.le_sub_one_of_lt (Nat.lt_two_pow_self)) tendsto_id
  apply ge_of_tendsto ((sum_limit D m).comp hp)
  refine .of_forall fun k => ?_
  simp only [Function.comp_apply,Nat.sub_add_cancel (show 1 ≤ 2^k by exact Nat.succ_le_of_lt (by positivity))]
  exact clock_lower D ht ha m k

end Ohmic.Slice
