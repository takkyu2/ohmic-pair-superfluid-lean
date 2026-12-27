module

public import Ohmic.ReflectFlow

/-! Reflection positivity preserved at an exact half slice. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Reflection

open Classical

open Net Flow Laplace Spin

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω} {J : V → V → ℝ} {t z : ℝ}

abbrev Test (V : Type) (b : Reservoir Ω) := Family (V × V) b →ₗ[ℝ] ℝ
abbrev Evolution (V : Type) (b : Reservoir Ω) :=
  Family V b →ₗ[ℝ] Family V b

def traceForm (V : Type) [Fintype V] (b : Reservoir Ω) : Test V b where
  toFun := ip (traceVec V b)
  map_add' := ip_add' _
  map_smul' := fun a v => ip_smul' a _ v

def dominates (P : Test V b) (S : Evolution V b) :=
  PSD (fun a d : Site V b => P (couple a d) - ip (S (single a)) (S (single d)))

theorem start : dominates (traceForm V b) LinearMap.id := by
  simp only [dominates,traceForm,LinearMap.coe_mk,AddHom.coe_mk,trace_identity,
    LinearMap.id_apply,sub_self]
  exact PSD.zero

variable {P : Test V b} {S : Evolution V b}

theorem dominates.positive (h : dominates P S) :
    PSD (fun a d => P (couple a d)) := by
  unfold dominates at h
  simpa only [sub_add_cancel] using h.add (ip_pos (fun a => S (single a)))

variable (r : V → Source Ω)

def moved (J : V → V → ℝ) (s : NNReal) (a : Site V b) : Site V b :=
  (a.1,(solo r J).move s a.1 a.2)

def mult (J : V → V → ℝ) (s : NNReal) (a : Site V b) :=
  (solo r J).fac 0 s a.1 a.2

def effect (J : V → V → ℝ) (s : NNReal) (a d : Site V b) :=
  interaction ((solo r J).r a.1) ((solo r J).r d.1) s a.2 d.2

omit [Fintype V] in
theorem coupled_diag (J : V → V → ℝ) (s : NNReal) (a d : Site V b) :
    (twin r J).diag b 0 s (couple a d) =
      ((mult r J s a * mult r J s d) * Real.exp (effect r J s a d)) •
        couple (moved r J s a) (moved r J s d) := by
  have hh (i : Ω) : (twin r J).r (a.1,d.1) i =
      (solo r J).r a.1 i - (solo r J).r d.1 i := rfl
  simp only [couple,map_smul,diag_node,smul_smul,mult,effect,fac,moved,move,move_diff hh,
    zero_mul,mul_zero,neg_zero,zero_add,← Real.exp_add]
  congr 2
  linarith only [log_diff hh s a.2 d.2]

omit [Fintype V] in
theorem single_diag (J : V → V → ℝ) (s : NNReal) (a : Site V b) :
    (solo r J).diag b 0 s (single a) = mult r J s a • single (moved r J s a) :=
  diag_node ..

theorem dominates.diagonal (h : dominates P S) (J : V → V → ℝ) (s : NNReal) :
    dominates (P.comp ((twin r J).diag b 0 s)) (S.comp ((solo r J).diag b 0 s)) := by
  have hk : PSD (effect (b := b) r J s) := interaction_psd
    (fun a : Site V b => (solo r J).r a.1) s Prod.snd
  have hp := h.positive.pull (moved r J s)
  unfold dominates at *
  have ht := (PSD.rank (mult (b := b) r J s)).mul
    ((hk.exp_sub_one.mul hp).add (h.pull (moved r J s)))
  convert ht using 1
  funext a d
  simp only [LinearMap.comp_apply,coupled_diag,single_diag,map_smul,smul_eq_mul,ip_smul,ip_smul']
  ring

end Ohmic.Fock.Reflection
