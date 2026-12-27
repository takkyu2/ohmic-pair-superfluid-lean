module

public import Ohmic.ReflectDiag

/-! Tensorizing the auxiliary jump and transporting the kernel inequality. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Reflection

open Classical

open Net Flow Laplace Spin

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω} {J : V → V → ℝ} {t z : ℝ}

/-- Auxiliary tensorized jump. Its simultaneous hops will be removed in the derivative. -/
def cross (r : V → Source Ω) (J : V → V → ℝ) : Spin Ω (V × V) :=
  {twin r J with B := fun i j => J i.1 j.1 * J i.2 j.2}

def wide (r : V → Source Ω) (J : V → V → ℝ) (t : ℝ) (s : NNReal) : Spin Ω (V × V) :=
  {twin r J with B := fun i j => (twin r J).B i j + τ s*t*(cross r J).B i j}

variable (r : V → Source Ω)

omit [Fintype V] in
theorem wide_eq (J : V → V → ℝ) (t : ℝ) (s : NNReal) (i j : V × V) :
    (wide r J t s).trans t s i j =
      (solo r J).trans t s i.1 j.1 * (solo r J).trans t s i.2 j.2 := by
  simp only [Spin.trans,wide,solo,twin,pairNet,cross,Prod.ext_iff]
  by_cases hx : i.1 = j.1 <;> by_cases hy : i.2 = j.2 <;>
    simp only [hx,hy,ite_true,ite_false,true_and,false_and,and_false] <;> ring

def mix (J : V → V → ℝ) (t : ℝ) (s : NNReal) (a : Site V b) : Vec (Site V b) :=
  ∑ i, (solo r J).trans t s i a.1 • ket (i,a.2)

theorem jump_couple (J : V → V → ℝ) (t : ℝ) (s : NNReal) (a d : Site V b) :
    (wide r J t s).jump b t s (couple a d) =
      ∑ i, ∑ j, ((solo r J).trans t s i a.1 * (solo r J).trans t s j d.1) •
        couple (i,a.2) (j,d.2) := by
  simp only [couple,map_smul,jump_node,Fintype.sum_prod_type,wide_eq,Finset.smul_sum,
    smul_smul,mul_comm (Real.exp _)]

theorem dominates.hop {P : Test V b} {S : Evolution V b}
    (h : dominates P S) (J : V → V → ℝ) (t : ℝ) (s : NNReal) :
    dominates (P.comp ((wide r J t s).jump b t s)) (S.comp ((solo r J).jump b t s)) := by
  unfold dominates at *
  convert combinations h (mix r J t s) using 1
  funext a d
  simp only [LinearMap.comp_apply,jump_couple,mix,br_sum,br_smul,br_sum',br_smul',br_kk,
    single,jump_node,map_sum,map_smul,smul_eq_mul,ip_left,ip_smul,ip_sum,ip_smul',
    Finset.mul_sum]
  conv_lhs => lhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype V] in
/-- The hopping modification leaves both half slices unchanged. -/
theorem wide_diag (J : V → V → ℝ) (t : ℝ) (s : NNReal) :
    (wide r J t s).diag b 0 s = (twin r J).diag b 0 s := rfl

/-- Associate all three maps before specializing to a particular transfer. -/
theorem dominates.triple {P : Test V b} {S : Evolution V b}
    {D A : Evolution (V × V) b} {d a : Evolution V b}
    (h : dominates (((P.comp D).comp A).comp D) (((S.comp d).comp a).comp d)) :
    dominates (P.comp (D.comp (A.comp D))) (S.comp (d.comp (a.comp d))) := by
  simpa only [LinearMap.comp_assoc] using h

theorem dominates.step {P : Test V b} {S : Evolution V b} (h : dominates P S)
    (J : V → V → ℝ) (t : ℝ) (s : NNReal) :
    dominates (P.comp ((wide r J t s).step b t 0 s)) (S.comp ((solo r J).step b t 0 s)) := by
  rw [Spin.step,Spin.step,wide_diag]
  exact (((h.diagonal r J s).hop r J t s).diagonal r J s).triple

theorem many (J : V → V → ℝ) (t : ℝ) (s : NNReal) (n : ℕ) :
    ∃ (P : Test V b) (S : Evolution V b), dominates P S ∧
      (∀ v, P v = ip (traceVec V b) (((wide r J t s).step b t 0 s)^[n] v)) ∧
      ∀ v, S v = ((solo r J).step b t 0 s)^[n] v := by
  induction n with
  | zero => exact ⟨_,_,start,fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨P,S,h,hP,hS⟩ := ih
    exact ⟨_,_,h.step r J t s,fun _ => hP _,fun _ => hS _⟩

theorem diagonal_bound (J : V → V → ℝ) (t : ℝ) (s : NNReal) (n : ℕ) (i : V)
    (f : Cloud b) :
    size (((solo r J).step b t 0 s)^[n] (node i f)) ≤
      Real.exp (cov f f) * ip (traceVec V b) (((wide r J t s).step b t 0 s)^[n]
        (node (i,i) (vacuum _))) := by
  obtain ⟨P,S,h,hP,hS⟩ := many (b := b) r J t s n
  unfold dominates at h
  have hh := h.nn (ket (i,f))
  rw [br_kk,sub_nonneg,couple,diff_self,map_smul,smul_eq_mul,hP,hS,ip_self] at hh
  exact hh

end Ohmic.Fock.Reflection
