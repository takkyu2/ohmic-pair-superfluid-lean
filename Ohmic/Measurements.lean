module

public import Ohmic.Worldline

/-!
# Measurability, fixed number and absolute clock bounds
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

variable {V : Type} {M : ℕ}

theorem raw_bounds {x : Line V M} (hx : legal x) (s : ℝ) (j : V) :
    raw x s j ∈ Icc (0 : ℤ) M := by
  let S := Finset.univ.filter fun i => s ≤ time x i
  by_cases h : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S (time x) h
    have hsi := (Finset.mem_filter.mp hi).2
    have he : raw x s j = raw x (time x i) j := by
      unfold raw
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hiff : time x k < s ↔ time x k < time x i := by
        refine ⟨fun h => h.trans_le hsi, fun h => lt_of_not_ge fun h' => ?_⟩
        exact h.not_ge (hmin k (Finset.mem_filter.mpr ⟨hk,h'⟩))
      simp only [hiff]
    exact he.symm ▸ hx.2.2.2 i j
  · have he : raw x s j = raw x 1 j := by
      unfold raw
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hs : time x i < s :=
        lt_of_not_ge fun he => h ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
      rw [ite_eq_left hs, ite_eq_left (hx.1 i).1.2]
    rw [he, hx.2.2.1]
    simp only [mem_Icc]
    omega

theorem occ_eq_raw {x : Line V M} (hx : legal x) (j : V) (s : ℝ) :
    occ x j s = raw x s j := by
  obtain ⟨h,k⟩ := raw_bounds hx s j
  unfold occ state
  dsimp
  exact_mod_cast (show ((min (raw x s j).toNat M : ℕ) : ℤ) = raw x s j by omega)

theorem occ_nonneg (x : Line V M) (j : V) (s : ℝ) : 0 ≤ occ x j s := by
  unfold occ
  positivity

theorem occ_le (x : Line V M) (j : V) (s : ℝ) : occ x j s ≤ M := by
  unfold occ
  exact_mod_cast (Nat.le_of_lt_succ (state x s j).isLt)

theorem raw_at_meas (w : Word V M) (j : V) {Y : Type} [MeasurableSpace Y]
    {τ : Y → ℕ → ℝ} {s : Y → ℝ} (hτ : Measurable τ) (hs : Measurable s) :
    Measurable (fun y => raw (w,τ y) (s y) j) := by
  simp only [raw,time]
  refine measurable_const.add ?_
  refine Finset.measurable_fun_sum (f := fun (i : Fin w.n) (y : Y) =>
    if τ y i.val < s y then jump (w.edge i) j else 0) Finset.univ (fun i _ => ?_)
  exact Measurable.ite (measurableSet_lt ((measurable_pi_apply i.val).comp hτ) hs)
    measurable_const measurable_const

variable [Fintype V]

theorem legal_meas (w : Word V M) : MeasurableSet {τ | legal (w,τ)} := by
  simp only [legal, Function.Injective, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
    (.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_)
      (.inter (MeasurableSet.iInter fun j => ?_)
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)))
  · refine MeasurableSet.inter (measurableSet_Ioo.preimage (measurable_pi_apply _)) ?_
    by_cases h : (w.edge i).1 = (w.edge i).2 <;> simp [h]
  · by_cases h : i = k
    · simp [h]
    · simp only [h, imp_false]
      exact (measurableSet_eq_fun (f := fun z : ℕ → ℝ => z i.val)
        (g := fun z => z k.val) (measurable_pi_apply _) (measurable_pi_apply _)).compl
  · exact measurableSet_eq_fun (raw_at_meas w j measurable_id measurable_const) measurable_const
  · exact (raw_at_meas w j measurable_id (measurable_pi_apply _)) measurableSet_Icc

theorem state_meas : Measurable (fun q : Line V M × ℝ => state q.1 q.2) := by
  have h : Measurable (fun p : Word V M × (ℕ → ℝ) × ℝ => state (p.1,p.2.1) p.2.2) := by
    apply measurable_from_prod_countable_right
    intro w
    refine Measurable.of_eval fun j => ?_
    exact (measurable_of_countable (fun z : ℤ =>
      (⟨min z.toNat M, Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (M+1)))).comp
      (raw_at_meas w j measurable_fst measurable_snd)
  exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

theorem occ_meas (j : V) : Measurable (fun q : Line V M × ℝ => occ q.1 j q.2) :=
  (measurable_of_countable (fun s : State V M => ((s j).val : ℝ))).comp state_meas

theorem BM.finite {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
    (f : X → ℝ) : BM f :=
  ⟨measurable_of_countable _, ∑ x, |f x|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x => Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)⟩

theorem diagBM (β : ℝ) (U : State V M → ℝ) :
    BM (fun x : Line V M => Real.exp (-(β * ∫ s, U (state x s) ∂unitTime))) :=
  ((BM.const β).mul (((BM.finite U).comp state_meas).avg unitTime)).neg.exp

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem jointOccBM : BM (fun q : Line V M × V × ℝ => occ q.1 q.2.1 q.2.2) := by
  refine ⟨?_, M, by positivity, fun q => ?_⟩
  · exact (measurable_of_countable (fun p : State V M × V => ((p.1 p.2).val : ℝ))).comp
      ((state_meas.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst)
  · dsimp only
    rw [abs_of_nonneg (occ_nonneg ..)]
    exact occ_le ..

theorem signalBM : BM (signal (V := V) (M := M)) := by
  unfold signal
  have h := jointOccBM (V := V) (M := M)
  have a : Measurable (fun q : Line V M × Index V => (q.1,q.2.1,q.2.2.1)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have b : Measurable (fun q : Line V M × Index V => (q.1,q.2.1,q.2.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have c : MeasurableSet {q : Line V M × Index V | 0 ≤ q.2.2.2} :=
    measurableSet_le measurable_const measurable_snd.snd.snd
  have d := BM.ite (p := fun q : Line V M × Index V => 0 ≤ q.2.2.2) c (h.comp b) (BM.const 0)
  exact (h.comp a).sub d

end Ohmic
