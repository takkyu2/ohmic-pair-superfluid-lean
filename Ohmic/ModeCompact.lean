module

public import Ohmic.SystemForm

/-! Compact attainment for the finite second-order operator, including singleton sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Split

variable {V C : Type} [Fintype V] [Fintype C] {T : Net V C} {K u : ℝ}

omit [Fintype V] in
theorem unit_compact : IsCompact {f : C → ℝ | scalarNorm f = 1} := by
  have h : IsCompact {f : C → ℝ | ∀ i, f i ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset (isClosed_eq (by unfold scalarNorm; fun_prop)
    continuous_const) ?_
  intro f hf i
  have he : scalarNorm f = 1 := hf
  have hl : f i ^ 2 ≤ 1 := (Finset.single_le_sum (f:=fun j => f j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq he
  exact ⟨by nlinarith,by nlinarith⟩

theorem unit_trial (T : Net V C) (u : ℝ) (a : C → ℝ) (ha : 0 < scalarNorm a) :
    ∃ f, scalarNorm f = 1 ∧ T.effective u f = T.effective u a / scalarNorm a := by
  let c := (Real.sqrt (scalarNorm a))⁻¹
  have hc : c^2 = (scalarNorm a)⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt ha.le]
  refine ⟨fun i => c*a i,?_,?_⟩
  · simp only [scalarNorm,mul_pow,← Finset.mul_sum]
    change c^2 * scalarNorm a = 1
    rw [hc,inv_mul_cancel₀ ha.ne']
  have h (i : C) : T.D i * (c*a i)^2 = c^2 * (T.D i * a i^2) := by ring
  have g (i j k : C) : T.neutral i j k * (c*a j*(c*a k)) =
      c^2 * (T.neutral i j k * (a j*a k)) := by ring
  simp only [effective,scalarCost,scalarHop,h,g,← Finset.mul_sum,hc]
  ring

theorem attained [Nonempty C] (hr : T.Regular K) (hu : 0 ≤ u) :
    ∃ a, scalarNorm a = 1 ∧ T.effective u a = T.effectiveEdge u := by
  have h : {f : C → ℝ | scalarNorm f = 1}.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty C)
    exact ⟨point i,by simp [scalarNorm,point,ite_pow]⟩
  have hc : Continuous (T.effective u) := by unfold effective scalarCost scalarHop; fun_prop
  obtain ⟨a,ha,hmin⟩ := unit_compact.exists_isMinOn h hc.continuousOn
  change scalarNorm a = 1 at ha
  refine ⟨a,ha,le_antisymm ?_ (by simpa [ha] using effective_le hr hu a)⟩
  refine le_csInf ⟨_,a,show 0 < scalarNorm a by rw [ha]; norm_num,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨f,hf,he⟩ := unit_trial T u b hb
  exact (hmin hf).trans_eq he

end Ohmic.Fock.Friedrichs
