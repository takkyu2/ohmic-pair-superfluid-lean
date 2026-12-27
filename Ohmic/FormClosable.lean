module

public import Ohmic.HeatApprox
public import Ohmic.FormSpace

/-! Closability without a low-frequency cutoff or a bound on the first moment of the bath. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {ρ : Reservoir Ω}
variable {t U K : ℝ} {T : Spin Ω C}

theorem compare_potential (hr : T.Control K) (ht : 0 ≤ t) (U : ℝ) (v : Family C ρ) :
    potential T U v ≤ graphEnergy T t U v + (t*K + T.bottom ρ t U - 1) * size v ∧
    graphEnergy T t U v ≤ potential T U v + (t*K + 1 - T.bottom ρ t U) * size v := by
  unfold graphEnergy Spin.energy potential
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hr.kin_le v) ht]
  · linarith only [mul_le_mul_of_nonneg_left (hr.neg_kin_le v) ht]

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace F] [CompleteSpace Y] in
theorem closable (hr : T.Control K) (ht : 0 ≤ t) (hu : 0 ≤ U)
    (i : Family C ρ →ₗ[ℝ] F) (J : F →L[ℝ] Y) (hi : DenseRange i)
    (hg : ∀ v, ‖i v‖^2 = graphEnergy T t U v) (hn : ∀ v, ‖J (i v)‖^2 = size v) :
    Function.Injective J := by
  let a := t*K + T.bottom ρ t U - 1
  let b := t*K + 1 - T.bottom ρ t U
  have hh (s : NNReal) (hs : 0 < s) (v : Family C ρ) (x : F) :
      regularized T U s v ≤ 2 * (‖i v - x‖^2 + a * ‖J (i v - x)‖^2) +
        2 * ((τ s)⁻¹ * ‖J x‖^2) := by
    refine hi.induction_on x (isClosed_le continuous_const (by fun_prop)) (fun w => ?_)
    rw [← map_sub,hg,hn,hn]
    exact (approx_le hr hu hs v w).trans (add_le_add
      (mul_le_mul_of_nonneg_left (compare_potential hr ht U (v-w)).1 (by norm_num)) le_rfl)
  apply (injective_iff_map_eq_zero J).mpr
  intro x hx
  have he (v : Family C ρ) : potential T U v ≤
      2 * (‖i v - x‖^2 + a * ‖J (i v)‖^2) := by
    apply le_of_tendsto ((potential_limit hr hu v).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:NNReal))))
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [map_sub,hx,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,add_zero] using hh s hs v x
  have he' (y : F) : ‖y‖^2 ≤ 2 * (‖y - x‖^2 + a * ‖J y‖^2) + b * ‖J y‖^2 := by
    refine hi.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) (fun v => ?_)
    rw [hg]
    refine (compare_potential hr ht U v).2.trans (add_le_add (he v) ?_)
    rw [hn]
  have hf := he' x
  simpa [hx] using hf

end Ohmic.Fock.Friedrichs
