module

public import Ohmic.Rate

/-!
# Time sampling without time discretisation of the measure

We work with left-continuous occupations. A sample at time one can stand for
time zero on closed legal paths. No probability-zero event is conditioned on.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

variable {V : Type} [MeasurableSpace V]

def ActiveAt (ν : Measure (Index V)) (j : V) : Prop :=
  ∀ (a b c d : ℝ), 0 ≤ a → a < b → b ≤ 1 → 0 ≤ c → c < d → d ≤ 1 →
    0 < ν ({j} ×ˢ Ioo a b ×ˢ Ioo c d)

def FullBath (ν : Measure (Index V)) : Prop := ∀ j, ActiveAt ν j

variable [Fintype V] [MeasurableSingletonClass V] {M : ℕ}

namespace Sample

theorem pick {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {P : X → Prop}
    (hs : μ s ≠ 0) (hp : ∀ᵐ x ∂μ, P x) : ∃ x ∈ s, P x := by
  by_contra! h
  exact hs (measure_mono_null (show s ⊆ {x | ¬P x} from h) (ae_iff.mp hp))

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem left {s : ℝ} {v : ℕ → ℝ} (hu : ∀ k, v k ≤ s)
    (hl : ∀ t, t < s → ∀ᶠ k in atTop, t < v k)
    (x : Line V M) (j : V) : ∀ᶠ k in atTop, occ x j (v k) = occ x j s := by
  have h : ∀ᶠ k in atTop, ∀ i, (time x i < v k ↔ time x i < s) := by
    rw [eventually_all]
    intro i
    by_cases hi : time x i < s
    · filter_upwards [hl _ hi] with k hk using iff_of_true hk hi
    · exact .of_forall fun k => iff_of_false (fun h => hi (h.trans_le (hu k))) hi
  filter_upwards [h] with k hk
  have he : raw x (v k) j = raw x s j := by simp only [raw, hk]
  simp only [occ,state,he]

def lower (s : ℝ) (k : ℕ) : ℝ := max 0 (s - 1/(k+1 : ℝ))

theorem lower_lt {s : ℝ} (hs : 0 < s) (k : ℕ) : lower s k < s :=
  max_lt hs (sub_lt_self _ (by positivity))

omit [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem approach {s : ℝ} {v : ℕ → ℝ} (h : ∀ k, v k ∈ Ioo (lower s k) s)
    (x : Line V M) (j : V) : ∀ᶠ k in atTop, occ x j (v k) = occ x j s := by
  refine left (fun k => (h k).2.le) (fun t ht => ?_) x j
  have hl : Tendsto (fun k : ℕ => 1/(k+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr ht))] with k hk
  exact (show t < s - 1/(k+1 : ℝ) by linarith).trans_le
    (le_max_right _ _) |>.trans (h k).1

theorem detect_on {μ : Measure (Line V M)} [IsFiniteMeasure μ]
    {ν : Measure (Index V)} [IsFiniteMeasure ν] {j : V} (hp : ActiveAt ν j)
    {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    {f : Line V M → ℝ} (hf : BM f)
    (ha : ∀ᵐ i ∂ν, Gram.Null μ ν signal (Gram.observe signal f i)) :
    Gram.Null μ ν signal (fun x => f x * (occ x j s - occ x j t)) := by
  have hF := signalBM (V := V) (M := M)
  have hex : ∀ k, ∃ u v, u ∈ Ioo (lower s k) s ∧ v ∈ Ioo (lower t k) t ∧
      Gram.Null μ ν signal (Gram.observe signal f (j,u,v)) := by
    intro k
    have h := hp (lower s k) s (lower t k) t (le_max_left _ _)
      (lower_lt hs.1 k) hs.2 (le_max_left _ _) (lower_lt ht.1 k) ht.2
    obtain ⟨⟨i,u,v⟩, ⟨hi,hu,hv⟩, he⟩ := pick
      h.ne' ha
    obtain rfl : i = j := hi
    exact ⟨u,v,hu,hv,he⟩
  choose u v hu hv he using hex
  obtain ⟨B,hB,hb⟩ := hf.bound
  obtain ⟨C, -, hc⟩ := hF.bound
  have e : (fun x => f x * (occ x j s - occ x j t)) = Gram.observe signal f (j,s,t) := by
    funext x
    simp [Gram.observe,signal,ht.1.le]
  rw [e]
  refine Gram.Null.limit (v := fun k => Gram.observe signal f (j,u k,v k))
    he hF (B := B*C) ?_ (Gram.obsBM hF hf _) ?_
  · intro k x
    unfold Gram.observe
    rw [abs_mul]
    exact mul_le_mul (hb x) (hc _) (abs_nonneg _) hB
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [approach hu x j, approach hv x j] with k hk hl
    have hv' : 0 ≤ v k := (le_max_left _ _).trans (hv k).1.le
    simp [Gram.observe,signal,hk,hl,hv',ht.1.le]

theorem detect_obs {μ : Measure (Line V M)} [IsFiniteMeasure μ]
    {ν : Measure (Index V)} [IsFiniteMeasure ν] (hp : FullBath ν)
    (j : V) {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    {f : Line V M → ℝ} (hf : BM f)
    (ha : ∀ᵐ i ∂ν, Gram.Null μ ν signal (Gram.observe signal f i)) :
    Gram.Null μ ν signal (fun x => f x * (occ x j s - occ x j t)) :=
  detect_on (hp j) hs ht hf ha

theorem detect {μ : Measure (Line V M)} [IsFiniteMeasure μ]
    {ν : Measure (Index V)} [IsFiniteMeasure ν] (hp : FullBath ν)
    (j : V) {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    Gram.Detect μ ν signal (fun x => occ x j s - occ x j t) :=
  fun _ hf => detect_obs hp j hs ht hf.1 (hf.obs signalBM)

end Sample
end Ohmic
