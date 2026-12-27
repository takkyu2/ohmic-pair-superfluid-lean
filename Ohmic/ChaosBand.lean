module

public import Ohmic.ChaosCoefficients

/-! Bounded tests in a frequency window exhausting every positive frequency. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

def window (b : Reservoir Ω) (K : ℕ) : Set Ω :=
  {i | √(b.ω i) ≤ K ∧ (b.ω i)⁻¹ ≤ K}

theorem measurable_window (b : Reservoir Ω) (K : ℕ) : MeasurableSet (window b K) :=
  (measurableSet_le b.meas.sqrt measurable_const).inter
    (measurableSet_le b.meas.inv measurable_const)

theorem exhaust (b : Reservoir Ω) (i : Ω) : ∀ᶠ K : ℕ in atTop, i ∈ window b K :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (√(b.ω i)))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((b.ω i)⁻¹)))

def bound (b : Reservoir Ω) (K : ℕ) (f : Ω → ℝ) : Ω → ℝ :=
  (window b K).indicator f

theorem bound_bm {K : ℕ} {f : Ω → ℝ} (h : Measurable f)
    (hp : ∀ i, 0 ≤ f i) (hK : ∀ i ∈ window b K, f i ≤ K) :
    BM (bound b K f) := by
  refine ⟨h.indicator (measurable_window b K),K,by positivity,fun i => ?_⟩
  by_cases hi : i ∈ window b K
  · rw [bound,Set.indicator_of_mem hi,abs_of_nonneg (hp i)]
    exact hK i hi
  rw [bound,Set.indicator_of_notMem hi,abs_zero]
  positivity

def probe (b : Reservoir Ω) (K : ℕ) {F : Ω → ℝ} (h : BM F) : Cloud b where
  val i := bound b K (fun j => √(b.ω j)) i * F i
  bm := (bound_bm b.meas.sqrt (fun _ => sqrt_nonneg _) (fun _ hi => hi.1)).mul h
  reg := by
    have hi : BM (bound b K (fun j => (b.ω j)⁻¹)) :=
      bound_bm b.meas.inv (fun i => (inv_pos.mpr (b.pos i)).le) (fun _ hi => hi.2)
    have hs : BM (bound b K (fun j => √(b.ω j))) :=
      bound_bm b.meas.sqrt (fun _ => sqrt_nonneg _) (fun _ hi => hi.1)
    convert hi.mul (hs.mul h) using 1
    funext i
    by_cases hm : i ∈ window b K <;> simp [bound,hm]

def flag (b : Reservoir Ω) (K : ℕ) := bound b K fun _ => (1:ℝ)

theorem one_probe (b : Reservoir Ω) (K : ℕ) {F : Ω → ℝ} (h : BM F) (i : Ω) :
    one (probe b K h) i = flag b K i * F i := by
  by_cases hm : i ∈ window b K
  · have hp := (Real.sqrt_pos.mpr (b.pos i)).ne'
    simp [one,probe,bound,flag,hm,hp]
  simp [one,probe,bound,flag,hm]

def slice (g : Room b) (n K : ℕ) (x : Fin n → Ω) :=
  residual g n x * ∏ i, flag b K (x i)

theorem slice_int (g : Room b) (n K : ℕ) : Integrable (slice g n K) (space b n) := by
  unfold slice
  simpa only [one_probe,mul_one] using diagonal_int g (probe b K (BM.const 1)) n

theorem Silent.slice_zero {g : Room b} (hg : Silent g) (n K : ℕ) {F : Ω → ℝ} (h : BM F) :
    (∫ x, slice g n K x * (∏ i, F (x i)) ∂space b n) = 0 := by
  simpa only [slice,one_probe,prod_mul_distrib,mul_assoc] using hg.diagonal (probe b K h) n

end Ohmic.Fock.Chaos
