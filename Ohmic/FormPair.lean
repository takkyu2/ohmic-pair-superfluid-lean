module

public import Ohmic.FormTilt

/-! Uniform contact dichotomy on all finite simple regular graphs away from the threshold. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Laplace

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable {J : V → V → ℝ} {p u t ε δ z n E D : ℝ}

theorem pair_window (hp : 1 < p) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hw : u ≠ 2*z) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (V : Type) [Fintype V] [Nontrivial V]
      [MeasurableSpace V] [MeasurableSingletonClass V] (J : V → V → ℝ), Lattice J z →
        contactWindow (pairNet J) p t (u*A p t) (d*A p t) 1
          (if u < 2*z then 1-ε else 0) (if u < 2*z then 1 else ε) := by
  have hd : 0 < |2*z-u| * ε/4 := div_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hw.symm)) he)
    (by norm_num)
  let d := |2*z-u| * ε/4
  have hc : 4*d = |2*z-u| * ε := by unfold d; ring
  have h₂ : 0 ≤ 2*z := by positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,binding_uniform hp hz hu,binding_uniform hp hz h₂,
    (binding_limit hp z u).eventually (gt_mem_nhds hd),
    (binding_limit hp z (2*z)).eventually (gt_mem_nhds hd)] with t ht h k hv hy
  intro V _ _ _ _ J hg n E D hD hn hE
  have ha := (h V J hg).trans_lt hv
  have hb := (k V J hg).trans_lt hy
  rw [sub_self,max_self,sub_zero] at hb
  have hr := pair_range hD
  have hi := contact_tilt hg hp (mem_Ioi.mp ht) hz hn hD hE
  have hl := threshold_slope (sub_ne_zero.mpr hw.symm) hc ha hb
    (div_nonneg hr.1 hn.le) ((div_le_one hn).mpr hr.2) hi
  simpa only [one_mul,sub_pos] using! hl

end Ohmic.Fock.Friedrichs
