module

public import Ohmic.NonBinding

/-! Vanishing of the excess trace forces every occupied history to be stationary. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical Bath


namespace Gram

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure I} [IsFiniteMeasure ν]
    {F : X × I → ℝ} {f : X → ℝ}

theorem obs_eq (hF : BM F) (hf : BM f) (he :
    (∫ x, damp ν F f x ∂μ)^2 = form μ (gauss ν F) f f) :
    ∀ᵐ i ∂ν, Null μ ν F (observe F f i) := by
  have h := expansion (μ := μ) (ν := ν) hF hf
  apply Null.obs_of_succ hf hF
  intro n
  have hn := h.summable.sum_le_tsum ({0,n+1} : Finset ℕ) fun i _ =>
    mul_nonneg (by positivity) (moment_nonneg hF (dampBM ν hF hf) i)
  simp only [Finset.sum_insert (show (0:ℕ) ∉ ({n+1} : Finset ℕ) by simp),
    Finset.sum_singleton, pow_zero, Nat.factorial_zero,Nat.cast_one,div_one,one_mul,
    moment_zero, h.tsum_eq, he, add_le_iff_nonpos_right] at hn
  exact le_antisymm (nonpos_of_mul_nonpos_right hn (by positivity))
    (moment_nonneg hF (dampBM ν hF hf) _)

end Gram

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

namespace Sample

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem no_hops {x : Line V M} (hx : legal x)
    (he : ∀ n (i : Fin (n+1)) (j : V), cell x i j = 0) : x.1.n = 0 := by
  obtain ⟨n,hn⟩ := (recover hx (fun _ => 1) (fun _ => 1) Int.cast).exists
  simpa [read,he,decode_zero,winding,mark] using hn.symm

variable {μ : Measure (Line V M)} [IsFiniteMeasure μ] {ν : Measure (Index V)} [IsFiniteMeasure ν]

theorem rigid (hp : FullBath ν) {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (t : V × V → ℝ) (U : State V M → ℝ)
    (ha : ∀ᵐ i ∂ν, Gram.Null μ ν signal (Gram.observe signal (single N β t U) i)) :
    ∀ᵐ x ∂μ, single N β t U x ≠ 0 → x.1.n = 0 := by
  let f := single N β t U
  have h : ∀ᵐ x ∂μ, ∀ n (i : Fin (n+1)) (j : V), f x * cell x i j * cell x i j = 0 := by
    simp only [ae_all_iff]
    intro n i j
    have hd : Gram.Null μ ν signal (fun x => f x * cell x i j) := by
      apply detect_obs hp j _ _ (singleBM ..) ha
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (show i.val + 1 ≤ n+1 by omega)
      · split
        · simp
        · rename_i hi
          refine ⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (by positivity), ?_⟩
          rw [div_le_iff₀ (by positivity), one_mul]
          exact_mod_cast i.isLt.le
    have hq := cell_detect hp i j hd
    by_contra hc
    have hs : 0 < μ (Function.support (fun x => f x * cell x i j * cell x i j)) :=
      pos_iff_ne_zero.mpr hc
    apply hq.2.not_gt
    refine Gram.strict (ι := fun k => Fin (k+1) × V) signalBM hq.1 hs
      (fun k x p => cell (n := k) x p.1 p.2)
      (fun _ => read t (fun _ => 0) (fun _ => 1))
      (fun _ p => cell_finite p.1 p.2) (fun _ p => cell_detect hp p.1 p.2) ?_
    intro x hx
    obtain ⟨hl,hx'⟩ := single_phase hβ (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    filter_upwards [recover hl t (fun _ => 0) (fun _ => 1)] with k hk
    rw [hk,one_mul,mul_assoc,phase_mul,phase_pos (mul_self_pos.mpr (right_ne_zero_of_mul hx)),
      mul_one]
    exact hx'.symm
  filter_upwards [h] with x hx he
  apply no_hops (single_phase hβ he).1
  intro n i j
  by_contra hc
  exact mul_ne_zero (mul_ne_zero he hc) hc (hx n i j)

end Sample

def moving (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) : Prop :=
  0 < paths V M (rate M β t) {x | single N β t U x ≠ 0 ∧ x.1.n ≠ 0}

theorem trace_strict (N : ℕ) (β : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (hβ : 0 < β) (hρ : ∀ j, 0 < ρ j univ)
    (hm : moving N β t U) :
    (Z1 N β ρ t U)^2 < Z2 N N β 0 ρ t U := by
  apply (trace_gram β ρ t U N).lt_of_ne
  intro he
  have hg : influence (M := M) false β 0 ρ = gauss (bath β ρ) signal := by
    funext p
    simp [influence,gauss,sub_eq_add_neg]
  rw [Z1, Z2,hg] at he
  have hr := Sample.rigid (full β ρ hβ hρ) hβ N t U
    (Gram.obs_eq signalBM (singleBM ..) he)
  apply hm.ne'
  refine measure_mono_null ?_ (ae_iff.mp hr)
  exact fun _ h ha => h.2 (ha h.1)

end Ohmic
