module

public import Ohmic.MirrorReport
public import Ohmic.Model

/-! Convergence of the nonlocal part of the two-species action. -/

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

def charge (x y : Line V M) (v : V) (t : ℝ) := source s v (idle x y t)

theorem charge_eq (x y : Line V M) (v : V) (t : ℝ) :
    charge s x y v t = occ x v t + (if s then (1:ℝ) else -1) * occ y v t := rfl

variable [Fintype V]

theorem density (x : Line V M) (v : V) : BM (occ x v) := by
  have he : BM (fun p : Line V M × ℝ => occ p.1 v p.2) := by
    refine ⟨occ_meas v,M,Nat.cast_nonneg _,fun p => ?_⟩
    rw [abs_of_nonneg (occ_nonneg ..)]
    exact occ_le ..
  exact he.sect x

theorem charge_bm (x y : Line V M) (v : V) : BM (charge s x y v) :=
  (density x v).add ((BM.const (if s then (1:ℝ) else -1)).mul (density y v))

def covariance (β : ℝ) (x y : Line V M) (v : V) :=
  ∫ p, charge s x y v p.1 * charge s x y v p.2 ∂mix β (ρ v)

variable [∀ v, IsFiniteMeasure (ρ v)]

theorem site_limit (β : ℝ) (hx : regular x) (hy : regular y) (v : V) :
    Tendsto (fun n => ∑ i, ∑ j, interaction ρ β (n+1) v (gap i j) *
        source s v (traceWord x y (n+1) i) * source s v (traceWord x y (n+1) j)) atTop
      (𝓝 (β * covariance s ρ β x y v)) := by
  let F : Test := fun n i j =>
    source s v (traceWord x y (n+1) i) * source s v (traceWord x y (n+1) j)
  have hh := charge_bm s x y v
  have he := continuum (ρ v) β (F:=F) ((hh.comp measurable_fst).mul (hh.comp measurable_snd))
    (sq_nonneg (2*(M:ℝ))) (fun _ _ _ => sources_le s v _ _) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (report hx hy),
        Measure.quasiMeasurePreserving_snd.ae (report hx hy)] with p hp hq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp,hq] with n hn hm
      simp only [sample,F,hn,hm,charge])
  simpa only [F,covariance,interaction,mul_sum,mul_assoc] using! he.const_mul β

theorem field_limit (β : ℝ) (hx : regular x) (hy : regular y) :
    Tendsto (fun n => field (interaction ρ β (n+1)) (source s) (traceWord x y (n+1))) atTop
      (𝓝 (β * ∑ v, covariance s ρ β x y v)) := by
  rw [mul_sum]
  exact tendsto_finsetSum _ (fun v _ => site_limit s ρ β hx hy v)

end Ohmic.Mirror
