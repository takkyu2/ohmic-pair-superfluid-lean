module

public import Ohmic.Nodes
public import Ohmic.Split
public import Ohmic.SpinPair

/-! Domination at nonnegative instantaneous interaction for general differences of local sources. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Bare

open Classical Net

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω}

open Flow Spin

variable {r : V → Source Ω} {J : V → V → ℝ} {u t : ℝ}

omit [Fintype V] in
theorem trans_le (r : V → Source Ω) (h : ∀ i j, 0 ≤ J i j) (ht : 0 ≤ t)
    (s : NNReal) (i j : V × V) :
    (twin r J).trans t s i j ≤
    (solo r J).trans t s i.1 j.1 * (solo r J).trans t s i.2 j.2 := by
  have hh := mul_nonneg (mul_nonneg (mul_nonneg (τ_nn s) ht) (h i.1 j.1))
    (mul_nonneg (mul_nonneg (τ_nn s) ht) (h i.2 j.2))
  simp only [Spin.trans,solo,twin,pairNet,Prod.ext_iff]
  by_cases hx : i.1 = j.1 <;> by_cases hy : i.2 = j.2 <;>
    simp only [hx,hy,ite_true,ite_false,true_and,false_and,and_false] at * <;> linarith

variable (J) (hp : ∀ i x, 0 ≤ r i x) {f a d g v w : Cloud b}
include hp

omit [Fintype V] in
theorem sources (i : V × V) :
    Difference ((twin r J).r i) ((solo r J).r i.1) ((solo r J).r i.2) :=
  ⟨fun _ => rfl,hp _,hp _⟩

omit [Fintype V] in
theorem next (hf : Split f a d) (s : NNReal) (i : V × V) :
    Split ((twin r J).move s i f)
      ((solo r J).move s i.1 a) ((solo r J).move s i.2 d) :=
  hf.next _ s (sources J hp i)

variable (hu : ∀ i j, 2 * (∫ x, r i x * r j x ∂b.μ) ≤ u * point i j)
include hu

omit [Fintype V] in
theorem fac_le (hf : Split f a d) (s : NNReal) (i : V × V) :
    (twin r J).fac u s i f ≤ (solo r J).fac 0 s i.1 a * (solo r J).fac 0 s i.2 d := by
  have hh := hf.log_le _ s (sources J hp i)
  change _ ≤ _ + _ * (∫ x, r i.1 x * r i.2 x ∂b.μ) at hh
  rw [fac,fac,fac,← Real.exp_add,Real.exp_le_exp]
  rw [show (twin r J).D i = point i.1 i.2 from rfl]
  linarith only [hh,mul_le_mul_of_nonneg_left (hu i.1 i.2) s.coe_nonneg]

variable {J}

omit [Fintype V] in
theorem amp_le (h : ∀ i j, 0 ≤ J i j) (ht : 0 ≤ t)
    (hf : Split f a d) (s : NNReal) (i j : V × V) :
    (twin r J).amp t u s i j f ≤
    (solo r J).amp t 0 s i.1 j.1 a * (solo r J).amp t 0 s i.2 j.2 d := by
  have hs : ∀ i j, 0 ≤ (solo r J).B i j := h
  refine (mul_le_mul (fac_le J hp hu hf s i)
      (mul_le_mul (trans_le r h ht s j i) (fac_le J hp hu (next J hp hf s i) s j)
        (fac_nn ..) (mul_nonneg (trans_nn (T:=solo r J) hs ht ..)
          (trans_nn (T:=solo r J) hs ht ..)))
      (mul_nonneg (trans_nn (T:=twin r J) (twin_nn r h) ht ..) (fac_nn ..))
      (mul_nonneg (fac_nn ..) (fac_nn ..))).trans_eq ?_
  unfold amp
  ring

theorem dominates (h : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i) (ht : 0 ≤ t)
    (hf : Split f a d) (hg : Split g v w) (s : NNReal) (n : ℕ) (i j : V × V) :
    (twin r J).elem t u s n i j f g ≤
    (solo r J).elem t 0 s n i.1 j.1 a v * (solo r J).elem t 0 s n i.2 j.2 d w := by
  induction n generalizing j g v w with
  | zero =>
    simp only [elem,Function.iterate_zero_apply,ip_node]
    split
    · rename_i he
      subst j
      simpa [← Real.exp_add,Real.exp_le_exp] using hf.cov_le hg
    · split_ifs <;> positivity
  | succ n ih =>
    rw [elem_succ (twin_control r hs),elem_succ (solo_control r hs),elem_succ (solo_control r hs),
      Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => ?_
    have hk := next J hp (next J hp hg s j) s (l,m)
    refine (mul_le_mul (amp_le hp hu h ht hg s j (l,m)) (ih hk (l,m))
      (elem_nn (twin_control r hs) (twin_nn r h) ht ..) (mul_nonneg (amp_nn (T:=solo r J) h ht ..)
        (amp_nn (T:=solo r J) h ht ..))).trans_eq ?_
    exact mul_mul_mul_comm ..

end Ohmic.Fock.Bare
