module

public import Ohmic.Transfer

/-! Coherent nodes, one-jump expansion and positivity. -/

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

open Flow

def basis (i : C) (v : Vec (Cloud b)) : Family C b := fun j => if j = i then v else 0

def node (i : C) (f : Cloud b) : Family C b := basis i (ek f)

theorem ip_node (i j : C) (f g : Cloud b) :
    ip (node i f) (node j g) = if i = j then Real.exp (cov f g) else 0 := by
  simp [ip,node,basis,apply_ite (br innerK),ite_apply,ek_inner,apply_ite (br innerK (ek f))]

theorem ip_sum {ι : Type} (l : Finset ι) (v : Family C b) (w : ι → Family C b) :
    ip v (∑ j ∈ l, w j) = ∑ j ∈ l, ip v (w j) := by
  simp only [ip,Finset.sum_apply,br_sum']
  exact Finset.sum_comm

theorem wave_induction {P : Family C b → Prop}
    (zero : P 0) (add : ∀ v w, P v → P w → P (v+w))
    (atom : ∀ (a : ℝ) (i : C) (f : Cloud b), P (a • node i f)) (v : Family C b) : P v := by
  have hm (i : C) (w : Vec (Cloud b)) : P (basis i w) := by
    induction w using packet_induction with
    | zero => convert zero using 1; ext1 j; simp [basis]
    | add u w a b =>
      convert add _ _ a b using 1
      ext1 j
      by_cases h : j = i <;> simp [basis,h]
    | atom a f =>
      convert atom (a/Real.exp (cov f f/2)) i f using 1
      ext1 j
      by_cases h : j = i <;> simp [node,basis,h,ek,smul_smul,Real.exp_ne_zero]
  have ha (l : Finset C) : P (∑ i ∈ l, basis i (v i)) := by
    induction l using Finset.induction_on with
    | empty => simpa using zero
    | @insert i l hi ih => rw [Finset.sum_insert hi]; exact add _ _ (hm _ _) ih
  have he : (∑ i, basis i (v i)) = v := by ext1 j; simp [Finset.sum_apply,basis]
  exact he ▸ ha Finset.univ

end Net

namespace Spin

open Flow Net

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
    {T : Spin Ω C} {K : ℝ}

def trans (T : Spin Ω C) (t : ℝ) (s : NNReal) (j i : C) :=
  (if j = i then 1 else 0) + τ s*t*T.B j i

omit [Fintype C] in
theorem trans_nn (hn : ∀ i j, 0 ≤ T.B i j) {t : ℝ} (ht : 0 ≤ t) (s : NNReal) (j i : C) :
    0 ≤ T.trans t s j i :=
  add_nonneg (by split <;> simp) (mul_nonneg (mul_nonneg (τ_nn s) ht) (hn _ _))

theorem jump_node (t : ℝ) (s : NNReal) (i : C) (f : Cloud b) :
    T.jump b t s (node i f) = ∑ j, T.trans t s j i • node j f := by
  ext1 k
  simp only [jump,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    node,basis,fromNbr,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,trans,add_smul,ite_smul,one_smul,zero_smul,smul_smul]

def move (T : Spin Ω C) (s : NNReal) (i : C) (f : Cloud b) :=
  update (T.r i) s f

def fac (T : Spin Ω C) (U : ℝ) (s : NNReal) (i : C) (f : Cloud b) :=
  Real.exp (-((s:ℝ)*(U*T.D i)) + -dlog (T.r i) s f)

omit [Fintype C] in
theorem fac_nn (U : ℝ) (s : NNReal) (i : C) (f : Cloud b) : 0 ≤ T.fac U s i f :=
  (Real.exp_pos _).le

omit [Fintype C] in
theorem diag_node (U : ℝ) (s : NNReal) (i : C) (f : Cloud b) :
    T.diag b U s (node i f) = T.fac U s i f • node i (T.move s i f) := by
  ext1 j
  by_cases h : j = i
  · simp [h,diag,node,basis,Flow.D,fac,move,S_exp,smul_smul,Real.exp_add]
  simp [h,diag,node,basis]

def amp (T : Spin Ω C) (t U : ℝ) (s : NNReal) (i j : C) (f : Cloud b) :=
  T.fac U s i f * (T.trans t s j i * T.fac U s j (T.move s i f))

omit [Fintype C] in
theorem amp_nn (hn : ∀ i j, 0 ≤ T.B i j) {t : ℝ} (ht : 0 ≤ t) (U : ℝ) (s : NNReal)
    (i j : C) (f : Cloud b) : 0 ≤ T.amp t U s i j f :=
  mul_nonneg (fac_nn ..) (mul_nonneg (trans_nn hn ht ..) (fac_nn ..))

theorem step_node (t U : ℝ) (s : NNReal) (i : C) (f : Cloud b) :
    T.step b t U s (node i f) = ∑ j,
      T.amp t U s i j f • node j (T.move s j (T.move s i f)) := by
  simp only [step,LinearMap.comp_apply,diag_node,map_smul,jump_node,map_sum,
    Finset.smul_sum,smul_smul,amp,mul_assoc]

def elem (T : Spin Ω C) (t U : ℝ) (s : NNReal) (n : ℕ) (i j : C) (f g : Cloud b) :=
  ip (node i f) ((T.step b t U s)^[n] (node j g))

theorem elem_succ (hr : T.Control K) (t U : ℝ) (s : NNReal) (n : ℕ)
    (i j : C) (f g : Cloud b) :
    T.elem t U s (n+1) i j f g = ∑ k, T.amp t U s j k g *
      T.elem t U s n i k f (T.move s k (T.move s j g)) := by
  rw [elem,Function.iterate_succ_apply,(step_sym hr t U s).iter,step_node,ip_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [ip_smul',← (step_sym hr t U s).iter]; rfl

theorem elem_nn (hr : T.Control K) (hn : ∀ i j, 0 ≤ T.B i j) {t : ℝ} (ht : 0 ≤ t) (U : ℝ)
    (s : NNReal) (n : ℕ) (i j : C) (f g : Cloud b) :
    0 ≤ T.elem t U s n i j f g := by
  induction n generalizing j g with
  | zero => simp only [elem,Function.iterate_zero_apply,ip_node]; split <;> positivity
  | succ n ih =>
    rw [elem_succ hr]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (amp_nn hn ht ..) (ih _ _)


end Spin

end Fock
end Ohmic
