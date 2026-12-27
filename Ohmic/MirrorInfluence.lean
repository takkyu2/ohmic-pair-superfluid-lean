module

public import Ohmic.MirrorCovariance

/-! Cancellation of the equal-time square with the two oscillator marginals. -/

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

open Bath

def equalTime (x y : Line V M) (v : V) :=
  (ρ v).real Set.univ * ∫ t, (charge s x y v t)^2 ∂unitTime

variable [Fintype V] [∀ v, IsFiniteMeasure (ρ v)]

theorem local_action (β : ℝ) (x y : Line V M) (v : V) :
    (∫ p, (signal (x,(v,p)) + (if s then (1:ℝ) else -1) * signal (y,(v,p)))^2 ∂mix β (ρ v)) =
      2 * equalTime s ρ x y v - 2 * covariance s ρ β x y v := by
  have h := charge_bm s x y v
  have h₁ := h.comp (measurable_fst (β:=ℝ))
  have h₂ := h.comp (measurable_snd (α:=ℝ))
  have he : (∫ p, (charge s x y v p.1)^2 + (charge s x y v p.2)^2 ∂mix β (ρ v)) =
      2 * equalTime s ρ x y v := by
    rw [integral_add ((h₁.pow 2).int _) ((h₂.pow 2).int _),
      ← integral_map_of_stronglyMeasurable measurable_fst (h.pow 2).meas.stronglyMeasurable,
      ← integral_map_of_stronglyMeasurable measurable_snd (h.pow 2).meas.stronglyMeasurable,
      Bath.fst, Bath.snd, integral_smul_measure, smul_eq_mul, ← two_mul]
    rfl
  rw [← he,covariance,← integral_const_mul,← integral_sub
    (((h₁.pow 2).add (h₂.pow 2)).int _) (((BM.const 2).mul (h₁.mul h₂)).int _)]
  apply integral_congr_ae
  filter_upwards [ae_pair β (ρ v)] with p hp
  simp only [signal,ite_eq_left hp.1.le,charge_eq]
  ring

variable [MeasurableSpace V] [MeasurableSingletonClass V]

omit [∀ v, IsFiniteMeasure (ρ v)] in
theorem level_eq (x y : Line V M) :
    (∫ t, level s ρ u (idle x y t) ∂unitTime) =
      u * overlap x y + ∑ v, equalTime s ρ x y v := by
  let A (v : V) (t : ℝ) := occ x v t * occ y v t
  let B (v : V) (t : ℝ) := (ρ v).real Set.univ * (charge s x y v t)^2
  have hA (v : V) (_ : v ∈ univ) : BM (A v) := (density x v).mul (density y v)
  have hB (v : V) (_ : v ∈ univ) : BM (B v) :=
    (BM.const _).mul ((charge_bm s x y v).pow _)
  change (∫ t, u * ∑ v, A v t + ∑ v, B v t ∂unitTime) = _
  rw [integral_add (((BM.const u).mul (BM.sum _ hA)).int _) ((BM.sum _ hB).int _),
    integral_const_mul,integral_finsetSum _ (fun v hv => (hA v hv).int _),
    integral_finsetSum _ (fun v hv => (hB v hv).int _),overlap,
    integral_prod _ (((densityBM x).mul (densityBM y)).int _),integral_count]
  simp only [B,integral_const_mul,equalTime,A]

theorem mass_limit (hβ : 0 ≤ β) (hx : regular x) (hy : regular y) :
    Tendsto (fun n => mass s ρ u β (traceWord x y (n+1))) atTop
      (𝓝 (influence s β u ρ (x,y))) := by
  have h := signalBM (V:=V) (M:=M)
  have hs := ((h.sect x).add ((BM.const (if s then (1:ℝ) else -1)).mul (h.sect y))).pow 2
  have hl := ((debit_limit s ρ u β hx hy).add (field_limit s ρ β hx hy)).rexp
  rw [level_eq] at hl
  simp only [influence,bathIntegral β ρ hs hβ,local_action,sum_sub_distrib,← mul_sum]
  have he : -(β*u) * overlap x y -
      β/2 * (2 * (∑ v, equalTime s ρ x y v) - 2 * (∑ v, covariance s ρ β x y v)) =
      -(β * (u * overlap x y + ∑ v, equalTime s ρ x y v)) + β * ∑ v, covariance s ρ β x y v := by
    ring
  rw [he]
  exact hl

end Ohmic.Mirror
