module

public import Ohmic.Hole

/-! Counter-winding matrices at half filling, including signed real bonds. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical Bath

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {N : ℕ} (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    {t : V × V → ℝ} {U : State V 1 → ℝ} {a : V × V → ℤ}

theorem influence_hole {x y : Line V 1} (hx : legal x) (hy : legal y) :
    influence true β u ρ (x,hole y) = Real.exp (-(β*u) * number x) *
    influence false β (-u) ρ (x,y) := by
  have hr : ∫ i, (signal (x,i) + signal (hole y,i))^2 ∂bath β ρ =
      ∫ i, (signal (x,i) - signal (y,i))^2 ∂bath β ρ := by
    have h : ∀ᵐ i ∂bath β ρ, 0 ≤ i.2.2 := by
      rw [ae_iff,bath,smul_apply,smul_eq_mul,Measure.sum_apply_of_countable]
      apply mul_eq_zero_of_right
      apply tsum_eq_zero_iff.mpr
      intro j
      have hset : MeasurableSet {i : Index V | ¬(0:ℝ) ≤ i.2.2} :=
        (measurableSet_le measurable_const measurable_snd.snd).compl
      rw [Measure.map_apply measurable_prodMk_left hset]
      exact ae_iff.mp ((ae_pair β (ρ j)).mono fun _ h => h.1.le)
    apply integral_congr_ae
    filter_upwards [h] with i hi
    simp only [signal, ite_eq_left hi,occ_hole hy]
    ring
  simp only [influence, ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,
    ← sub_eq_add_neg,hr,overlap_hole hx hy, ← Real.exp_add]
  congr 1
  ring

omit [MeasurableSingletonClass V] [MeasurableSpace V] in
theorem single_support {x : Line V 1} (h : single N β t U x ≠ 0) :
    legal x ∧ number x = N := by
  by_contra hh
  exact h (by simp [single,hh])

theorem hole_prod (r : ℝ) (f : Line V 1 × Line V 1 → ℝ) :
    (∫ p, f p ∂(paths V 1 r).prod (paths V 1 r)) =
    ∫ p, f (p.1,hole p.2) ∂(paths V 1 r).prod (paths V 1 r) := by
  let he : Line V 1 ≃ᵐ Line V 1 :=
    ⟨⟨hole,hole,hole_inv,hole_inv⟩,hole_meas,hole_meas⟩
  let e := (MeasurableEquiv.refl (Line V 1)).prodCongr he
  let μ := paths V 1 r
  have hp : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod (hole_preserves _)
  exact (hp.integral_comp' f).symm

theorem response_hole (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hu : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m)
    (b c : ℤ → ℝ) :
    response true N β u ρ t U a b c =
      Real.exp (-(β*u) * N) * response false N β (-u) ρ t U a b (fun w => c (-w)) := by
  unfold response form
  rw [hole_prod,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [winding_hole _ ha,single_hole hn β ht hu]
  by_cases hx : single N β t U p.1 = 0
  · simp [hx]
  by_cases hy : single N β t U p.2 = 0
  · simp [hy]
  obtain ⟨hl,hc⟩ := single_support β hx
  rw [influence_hole β u ρ hl (single_support β hy).1,hc]
  ring

theorem counter_identity (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hu : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m)
    (w v : ℤ) :
    Mwind true N β u ρ t U a w (-v) =
    Real.exp (-(β*u) * N) * Mwind false N β (-u) ρ t U a w v := by
  have h := response_hole β u ρ hn ht ha hu (fun z => if z = w then 1 else 0)
    (fun z => if z = -v then 1 else 0)
  simpa only [response,neg_inj,ite_mul,one_mul,zero_mul,Mwind] using! h

theorem counter_psd (hβ : 0 < β) (hu' : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hu : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m)
    (S : Finset ℤ) (c : ℤ → ℝ) :
    0 ≤ quad (fun w v => Mwind true N β u ρ t U a w (-v)) S c := by
  have h := mul_nonneg (Real.exp_nonneg (-(β*u) * N))
    (gram_psd N β (-u) ρ t U a hβ (neg_nonpos.mpr hu') S c)
  simp only [quad, Finset.mul_sum] at h ⊢
  simpa only [counter_identity β u ρ hn ht ha hu,
    mul_left_comm (c _ * c _) (Real.exp _)] using h

theorem counter_drag (hβ : 0 < β) (hu' : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hu : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m) :
    response true N β u ρ t U a Int.cast Int.cast ≤ 0 := by
  rw [response_hole β u ρ hn ht ha hu]
  have he : response false N β (-u) ρ t U a Int.cast (fun w => ((-w:ℤ):ℝ)) =
      -response false N β (-u) ρ t U a Int.cast Int.cast := by
    simp only [response,form,Int.cast_neg,neg_mul,mul_neg,integral_neg]
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    (neg_nonpos.mpr (wind_nonneg N β (-u) ρ t U a hβ (neg_nonpos.mpr hu')))

end Ohmic
