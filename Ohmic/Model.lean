module

public import Ohmic.Bath

/-!
# Two equal species

The kernel uses the compensated (adiabatic) coupling u. A common bath couples
to the sum, a differential bath to the difference. The path amplitudes include
only one-particle hops. The finite occupation cutoff may exceed the particle number.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical
open Bath

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V]

def overlap (x y : Line V M) : ℝ :=
  ∫ q, occ x q.1 q.2 * occ y q.1 q.2 ∂(Measure.count.prod unitTime)

def influence (common : Bool) (β u : ℝ) (ρ : V → Measure ℝ) (p : Line V M × Line V M) : ℝ :=
  Real.exp (-(β*u) * overlap p.1 p.2 -
    ∫ i, (signal (p.1,i) + (if common then (1:ℝ) else -1) * signal (p.2,i))^2 ∂bath β ρ)

def sector (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ)
    (a : V × V → ℤ) (w : ℤ) (x : Line V M) : ℝ :=
  if winding a x = w then single N β t U x else 0

def Mwind (common : Bool) (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ)
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ) (w v : ℤ) : ℝ :=
  form (paths V M (rate M β t)) (influence common β u ρ)
    (sector N β t U a w) (sector N β t U a v)

def reachable (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ)
    (a : V × V → ℤ) (w : ℤ) : Prop :=
  0 < paths V M (rate M β t) (Function.support (sector N β t U a w))

def quad (K : ℤ → ℤ → ℝ) (S : Finset ℤ) (c : ℤ → ℝ) : ℝ :=
  ∑ w ∈ S, ∑ v ∈ S, c w * c v * K w v

def response (common : Bool) (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ)
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ) (b c : ℤ → ℝ) : ℝ :=
  form (paths V M (rate M β t)) (influence common β u ρ)
    (fun x => b (winding a x) * single N β t U x)
    (fun y => c (winding a y) * single N β t U y)

def dress (β u : ℝ) (x : Line V M) : ℝ :=
  Real.exp ((-(β*u)/2) * overlap x x)

variable [MeasurableSingletonClass V]

theorem densityBM (x : Line V M) : BM (fun q : V × ℝ => occ x q.1 q.2) :=
  jointOccBM.sect x

theorem overlapBM : BM (fun p : Line V M × Line V M => overlap p.1 p.2) := by
  have h := jointOccBM (V := V) (M := M)
  have a : Measurable (fun p : (Line V M × Line V M) × (V × ℝ) => (p.1.1,p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have b : Measurable (fun p : (Line V M × Line V M) × (V × ℝ) => (p.1.2,p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have he := ((h.comp a).mul (h.comp b)).avg ((Measure.count : Measure V).prod unitTime)
  exact he

theorem dressBM (β u : ℝ) : BM (dress (V := V) (M := M) β u) :=
  ((BM.const _).mul (overlapBM.comp (measurable_id.prodMk measurable_id))).exp

omit [Fintype V] [MeasurableSingletonClass V] in
theorem dress_pos (β u : ℝ) (x : Line V M) : 0 < dress β u x := Real.exp_pos _

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem sectorBM (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ)
    (a : V × V → ℤ) (w : ℤ) : BM (sector N β t U a w) := by
  have h : Measurable (fun x : Line V M => winding a x) :=
    (measurable_of_countable (fun y : Word V M => ∑ i, a (y.edge i))).comp measurable_fst
  exact BM.ite (p := fun x => winding a x = w)
    (measurableSet_eq_fun h measurable_const) (singleBM N β t U) (BM.const _)

theorem ghost_diff (x y : Line V M) :
    ∫ i, (signal (x,i) - signal (y,i))^2 ∂ghost V =
      overlap x x + overlap y y - 2 * overlap x y := by
  have hs := signalBM (V := V) (M := M)
  rw [ghostIntegral (((hs.sect x).sub (hs.sect y)).pow 2)]
  have a := densityBM x
  have b := densityBM y
  unfold overlap
  rw [← integral_const_mul, ← integral_add ((a.mul a).int _) ((b.mul b).int _),
    ← integral_sub (((a.mul a).add (b.mul b)).int _) (((BM.const _).mul (a.mul b)).int _)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [signal, show ¬(0:ℝ) ≤ -1 by norm_num, ite_false]
  ring

variable (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]

theorem influenceBM (common : Bool) :
    BM (influence (M := M) common β u ρ) := by
  let c := if common then (1:ℝ) else -1
  have h := signalBM (V := V) (M := M)
  have hc : BM (fun p : (Line V M × Line V M) × Index V =>
      (signal (p.1.1,p.2) + c * signal (p.1.2,p.2))^2) :=
    ((h.comp (measurable_fst.fst.prodMk measurable_snd)).add
      ((BM.const c).mul (h.comp (measurable_fst.snd.prodMk measurable_snd)))).pow 2
  exact (((BM.const _).mul overlapBM).sub (hc.avg (bath β ρ))).exp

theorem factor (hβ : 0 ≤ β) (hu : u ≤ 0) (p : Line V M × Line V M) :
    influence false β u ρ p =
      dress β u p.1 * dress β u p.2 * gauss (extended β u ρ) signal p := by
  have hs := signalBM (V := V) (M := M)
  have h := ((hs.sect p.1).sub (hs.sect p.2)).pow 2
  have hb : 0 ≤ -(β*u)/2 := div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hu))
    (by norm_num)
  have hfin : IsFiniteMeasure (ENNReal.ofReal (-(β*u)/2) • ghost V) := by
    rw [isFiniteMeasure_iff, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  simp only [influence, Bool.false_eq_true, ite_false, neg_one_mul, ← sub_eq_add_neg, dress,
    gauss, extended, ← Real.exp_add]
  rw [integral_add_measure (h.int (bath β ρ))
    (h.int (ENNReal.ofReal (-(β*u)/2) • ghost V)), integral_smul_measure,
    ENNReal.toReal_ofReal hb, smul_eq_mul, ghost_diff]
  congr 1
  ring

theorem gram_identity {μ : Measure (Line V M)}
    (hβ : 0 ≤ β) (hu : u ≤ 0) (f g : Line V M → ℝ) :
    form μ (influence false β u ρ) f g =
    form μ (gauss (extended β u ρ) signal)
      (fun x => f x * dress β u x) (fun x => g x * dress β u x) := by
  unfold form
  apply integral_congr_ae
  filter_upwards with p
  rw [factor β u ρ hβ hu]
  ring

end Ohmic
