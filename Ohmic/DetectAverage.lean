module

public import Ohmic.Recognition

/-! Integrals and exponentials of multipliers preserving the Gaussian null space. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Gram.Detect

open Classical

variable {X I J : Type} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure I} [IsFiniteMeasure ν]
    {F : X × I → ℝ}

theorem integral {G : X × J → ℝ} {η : Measure J} [IsFiniteMeasure η] (hF : BM F)
    (hG : BM G) (hd : ∀ᵐ j ∂η, Detect μ ν F (fun x => G (x,j))) :
    Detect μ ν F (fun x => ∫ j, G (x,j) ∂η) := by
  intro f hf
  let g := fun x => f x * ∫ j, G (x,j) ∂η
  have hg : BM g := hf.1.mul (hG.avg η)
  have h : BM (fun q : J × X × X =>
      f q.2.1 * G (q.2.1,q.1) * g q.2.2 * gauss ν F q.2) :=
    (((hf.1.comp (by fun_prop)).mul (hG.comp (by fun_prop))).mul
      (hg.comp (by fun_prop))).mul ((gaussBM ν hF).comp measurable_snd)
  refine ⟨hg,?_⟩
  have he : (∫ j, form μ (gauss ν F) (fun x => f x * G (x,j)) g ∂η) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hd] with j hj
    exact (hj hf).orthogonal hF hg
  unfold form at he ⊢
  rw [integral_integral_swap (f := fun j (p : X × X) =>
    f p.1 * G (p.1,j) * g p.2 * gauss ν F p) (h.int _)] at he
  simp only [integral_mul_const,integral_const_mul] at he
  exact he

theorem exponential {v : X → ℝ} (hF : BM F) (hv : BM v) (hd : Detect μ ν F v) :
    Detect μ ν F (fun x => Real.exp (v x)) := by
  intro f hf
  let g := fun (n : ℕ) (x : X) => ∑ i ∈ Finset.range n, v x^i / i.factorial
  have hg (n) : Detect μ ν F (g n) := by
    have hp (i : ℕ) : Detect μ ν F (fun x => v x^i) := by
      induction i with
      | zero => simp only [pow_zero]; exact const 1
      | succ n ih => simp only [pow_succ]; exact ih.mul hd
    unfold g
    refine Detect.sum _ ?_ hF
    intro i _
    simp only [div_eq_mul_inv]
    exact (hp i).mul (const _)
  obtain ⟨B,hB,hb⟩ := hv.bound
  obtain ⟨A,_,ha⟩ := hf.1.bound
  refine Null.limit (v:=fun n x => f x * g n x) (fun n => hg n hf) hF
    (B:=A*Real.exp B) ?_ (hf.1.mul hv.exp) ?_
  · intro n x
    rw [abs_mul]
    refine mul_le_mul (ha x) ?_ (abs_nonneg _) ((abs_nonneg _).trans (ha x))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hlim := NormedSpace.expSeries_div_hasSum_exp B
    rw [← Real.exp_eq_exp_ℝ] at hlim
    rw [← hlim.tsum_eq]
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (hlim.summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity))
    simp only [abs_div,Nat.abs_cast,abs_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb x) i) (by positivity)
  intro x
  have ht := NormedSpace.expSeries_div_hasSum_exp (v x)
  rw [← Real.exp_eq_exp_ℝ] at ht
  exact ht.tendsto_sum_nat.const_mul _

end Ohmic.Gram.Detect
