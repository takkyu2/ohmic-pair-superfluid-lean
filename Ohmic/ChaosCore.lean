module

public import Ohmic.ChaosUnique
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The exponential vectors form a core for the full symmetric free form. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

open scoped InnerProductSpace

theorem Fixed.closure {g : Room b} (hg : Fixed g) : g ∈ _root_.closure (Set.range (place b)) := by
  let K := (LinearMap.range (place b)).topologicalClosure
  have : CompleteSpace K := (LinearMap.range (place b)).isClosed_topologicalClosure.completeSpace_coe
  have hp : K.starProjection g ∈ _root_.closure (Set.range (place b)) := K.starProjection_apply_mem g
  have ho := Submodule.sub_starProjection_mem_orthogonal (K:=K) g
  have hs : Silent (g-K.starProjection g) := by
    intro v
    have hv : place b v ∈ K := (LinearMap.range (place b)).le_topologicalClosure ⟨v,rfl⟩
    exact ho _ hv
  rwa [sub_eq_zero.mp (hs.null (hg.sub (Fixed.of_closure hp)))]

theorem dense (g : Sample Ω → ℝ) (h : MemLp g 2 (joined b))
    (he : ∀ e : Shuffle, ∀ᵐ p ∂joined b, g (rotate e p) = g p) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Vec (Cloud b), eLpNorm (g - lift b (packet v)) 2 (joined b) < ENNReal.ofReal ε := by
  let y := h.toLp g
  have hy : ⇑y =ᵐ[joined b] g := h.coeFn_toLp
  have hf : Fixed y := by
    intro e
    apply Lp.ext
    apply (Lp.coeFn_compMeasurePreserving y (rotate_mp b e)).trans
    filter_upwards [hy,(rotate_mp b e).quasiMeasurePreserving.ae hy,he e] with p hp hq heq
    rw [Function.comp_apply, hq, hp, heq]
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp hf.closure ε hε
  refine ⟨v,?_⟩
  have hc : ⇑(y-place b v) =ᵐ[joined b] g - lift b (packet v) := by
    apply (Lp.coeFn_sub ..).trans
    exact hy.sub (place_ae v)
  rw [dist_eq_norm,Lp.norm_def] at hv
  rw [← eLpNorm_congr_ae hc]
  exact (ENNReal.toReal_lt_toReal (Lp.memLp (y-place b v)).ne ENNReal.ofReal_ne_top).mp
    (by rw [ENNReal.toReal_ofReal hε.le]; exact hv)

end Ohmic.Fock.Chaos
