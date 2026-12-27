module

public import Ohmic.Nodes

/-! Extending coherent matrix-element estimates to the variational domain. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

namespace Net

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}

def Rate (L : Family C b →ₗ[ℝ] Family C b) (c : ℝ) (v w : Family C b) :=
  ∃ A : ℝ, ∀ n : ℕ, |ip v (L^[n] w)| ≤ A*c^n

variable {L : Family C b →ₗ[ℝ] Family C b} {c : ℝ} {v w : Family C b}

theorem Rate.symm (hl : Symmetric L) (h : Rate L c v w) : Rate L c w v := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,fun n => ?_⟩
  rw [hl.iter,swap]
  exact hA n

theorem rate_left (h : ∀ i f, Rate L c (node i f) w) (v : Family C b) :
    Rate L c v w := by
  induction v using wave_induction with
  | zero => exact ⟨0,fun _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨A+B,fun n => ?_⟩
    rw [ip_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add (hA n) (hB n))
  | atom a i f =>
    obtain ⟨A,hA⟩ := h i f
    refine ⟨|a| * A,fun n => ?_⟩
    rw [ip_smul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA n) (abs_nonneg _)

theorem rate_bound (hl : Symmetric L) (hc : 0 < c)
    (h : ∀ i j f g, Rate L c (node i f) (node j g)) (v : Family C b) :
    ip v (L v) ≤ c * size v := by
  have hh := rate_left (fun i f => Rate.symm hl (rate_left (fun j g => h j i g f) v)) v
  obtain ⟨A,hA⟩ := hh
  exact hl.growth hc _ ⟨A,fun n => (le_abs_self _).trans (hA n)⟩

theorem τ_tendsto : Tendsto τ (𝓝[>] (0:NNReal)) (𝓝 0) := by
  have ht : Continuous τ := by unfold τ; fun_prop
  simpa [ContinuousWithinAt,τ] using ht.continuousWithinAt (s := Ioi 0) (x := 0)

end Net

namespace Spin

open Net

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
    {T : Spin Ω C} [Nonempty C] {K t U e : ℝ}

/-- From a product bound on time slices to the bottom of the original form. -/
theorem transfer_lower (hr : T.Control K) (hu : 0 ≤ U)
    (hb : ∀ᶠ s in 𝓝[>] (0:NNReal), ∀ v : Family C b,
      ip v (T.step b t U s v) ≤ (1 - τ s*e)^2 * size v) :
    2*e ≤ T.bottom b t U := by
  apply T.bottom_ge
  intro v
  have hx := ((tendsto_const_nhds (x := 2*e)).sub (τ_tendsto.mul_const (e^2))).mul_const
    (size v)
  rw [zero_mul,sub_zero] at hx
  have hy := tendsto_const_nhds (x := T.fieldEnergy v + U*T.penalty v) (f := 𝓝[>] (0:NNReal))
  apply le_of_tendsto_of_tendsto hx
    (hy.sub (((hr.kin_limit hu v).mono_left nhdsWithin_le_nhds).const_mul t))
  filter_upwards [hb,self_mem_nhdsWithin] with s hs hs'
  apply le_of_mul_le_mul_left _ (τ_pos (show 0 < s from hs'))
  have h := hs v
  rw [step_eq] at h
  linarith only [h,hr.pre hu s v]


end Spin

end Fock
end Ohmic
