module

public import Ohmic.Winding

/-! Pointwise number conservation and the map of the clock measure under involutions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

variable {V : Type} {M : ℕ}

theorem post {x : Line V M} (hx : legal x) (i : Fin x.1.n) :
    ∃ s, ∀ j, raw x s j = raw x (time x i) j + jump (x.1.edge i) j := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ k,
      (time x k < time x i + 1 / (m+1:ℝ) ↔ time x k ≤ time x i) := by
    rw [eventually_all]
    intro k
    by_cases hk : time x k ≤ time x i
    · exact .of_forall fun m => iff_of_true
        (hk.trans_lt (lt_add_of_pos_right _ (by positivity))) hk
    · have hl : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hk)))] with m hm
      exact iff_of_false (not_lt.mpr (by linarith)) hk
  obtain ⟨m,hm⟩ := h.exists
  refine ⟨time x i + 1/(m+1:ℝ), fun j => ?_⟩
  have ht : ∀ k, (if time x k < time x i + 1/(m+1:ℝ) then jump (x.1.edge k) j else 0) =
      (if time x k < time x i then jump (x.1.edge k) j else 0) +
      (if i = k then jump (x.1.edge i) j else 0) := by
    intro k
    simp only [hm]
    by_cases he : i = k
    · simp [he]
    · have hne := fun h => he ((hx.2.1 h).symm)
      simp [he, le_iff_lt_or_eq,show time x k ≠ time x i from hne]
  simp only [raw,ht,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,add_assoc]

theorem src_dst {x : Line V 1} (hx : legal x) (i : Fin x.1.n) :
    occ x (x.1.edge i).1 (time x i) = 1 ∧ occ x (x.1.edge i).2 (time x i) = 0 := by
  obtain ⟨s,h⟩ := post hx i
  have h1 := raw_bounds hx s (x.1.edge i).1
  have h2 := raw_bounds hx s (x.1.edge i).2
  have h3 := raw_bounds hx (time x i) (x.1.edge i).1
  have h4 := raw_bounds hx (time x i) (x.1.edge i).2
  have hn := (hx.1 i).2
  simp [h,jump,hn,hn.symm] at h1 h2
  simp only [mem_Icc] at h3 h4
  rw [occ_eq_raw hx,occ_eq_raw hx]
  constructor <;> norm_cast <;> omega

theorem hard_core_boson {x : Line V 1} (hx : legal x) (i : Fin x.1.n) : boson x i = 1 := by
  simp [boson,(src_dst hx i).1,(src_dst hx i).2]

variable [Fintype V]

theorem jump_sum (e : V × V) : ∑ j, jump e j = 0 := by
  simp [jump,Finset.sum_sub_distrib, Finset.sum_ite_eq]

theorem particle_count {x : Line V M} (hx : legal x) (s : ℝ) :
    (∑ j, occ x j s) = (number x : ℝ) := by
  simp only [occ_eq_raw hx, ← Int.cast_sum]
  suffices h : (∑ j, raw x s j) = (number x : ℤ) by rw [h, Int.cast_natCast]
  unfold raw number
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  rw [Nat.cast_sum]
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : time x i < s <;> simp [hi,jump_sum]

theorem count_preserved {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → A} (h : Function.Involutive f) : MeasurePreserving f Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,
    Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite s (Set.toFinite _)]
  congr 1
  apply Finset.card_bij (fun x _ => f x)
  · simp
  · exact fun _ _ _ _ e => h.injective e
  · intro y hy
    exact ⟨f y, by simpa [h y] using hy, h y⟩

variable [MeasurableSpace V] [MeasurableSingletonClass V]

abbrev Labels (V : Type) (M n : ℕ) := State V M × (Fin n → V × V)

theorem path_transform {f : Line V M → Line V M} (hf : Measurable f)
    (d : ∀ n, Labels V M n → Labels V M n) (hd : ∀ n, Function.Involutive (d n))
    (τ : ∀ n, (Fin n → ℝ) → (Fin n → ℝ))
    (hτ : ∀ n, MeasurePreserving (τ n)
      (Measure.pi fun _ => unitTime) (Measure.pi fun _ => unitTime))
    (he : ∀ n, f ∘ place n = place n ∘ Prod.map (d n) (τ n))
    (r : ℝ) : MeasurePreserving f (paths V M r) (paths V M r) := by
  refine ⟨hf, ?_⟩
  rw [paths, Measure.map_sum hf.aemeasurable]
  congr 1
  funext n
  have hp : MeasurePreserving (Prod.map (d n) (τ n)) (clocks V M n) (clocks V M n) :=
    (count_preserved (hd n)).prod (hτ n)
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_map hf (place_meas n), he,
    ← Measure.map_map (place_meas n) hp.measurable, hp.map_eq]

end Ohmic
