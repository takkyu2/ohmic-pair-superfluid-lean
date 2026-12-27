module

public import Ohmic.TraceStrict

/-! Open sets of clocks for any one-particle loop, including a two-hop reversal. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical Bath

variable {V : Type} {M n : ℕ}

section
variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem ordered_positive {r : ℝ} (hr : 0 < r) (l : Labels V M n) {A : Set (Line V M)}
    (h : ∀ τ : Fin n → ℝ, StrictMono τ → (∀ i, τ i ∈ Ioo 0 1) → place n (l,τ) ∈ A) :
    0 < paths V M r A := by
  let s := fun i : Fin n => Ioo ((i.val:ℝ)/(n+1:ℝ)) ((i.val+1:ℝ)/(n+1:ℝ))
  have hu : ∀ i : Fin n, ((i.val+1:ℝ)/(n+1:ℝ)) ≤ 1 := by
    intro i
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show i.val+1 ≤ n+1 by omega)
  have hs : ∀ i, 0 < unitTime (s i) := fun i => pos_time (by positivity)
    (div_lt_div_of_pos_right (lt_add_one _) (by positivity)) (hu i)
  rw [paths, Measure.sum_apply_of_countable]
  refine lt_of_lt_of_le ?_ (le_tsum _ n)
  rw [smul_apply,smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (Measure.le_map_apply (place_meas n).aemeasurable _)
  refine lt_of_lt_of_le ?_ (measure_mono (s := {l} ×ˢ univ.pi s) ?_)
  · rw [clocks,Measure.prod_prod,Measure.count_singleton,one_mul,Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hs i).ne')
  · rintro ⟨l',τ⟩ ⟨hl,hτ⟩
    obtain rfl : l' = l := hl
    have ht := fun i => hτ i (mem_univ _)
    apply h
    · intro i j hij
      apply ((ht i).2.trans_le _).trans (ht j).1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    · exact fun i => ⟨lt_of_le_of_lt (by positivity) (ht i).1, (ht i).2.trans_le (hu i)⟩

end

namespace Walk

def one (i : V) : State V 1 := fun j => if i = j then 1 else 0

def edges (v : Fin (n+1) → V) (k : Fin n) := (v k.castSucc, v k.succ)

def line (v : Fin (n+1) → V) (τ : Fin n → ℝ) : Line V 1 :=
  place n ((one (v 0), edges v),τ)

theorem jumps (v : Fin (n+1) → V) (j : V) (i : Fin (n+1)) :
    ((one (v 0) j).val : ℤ) + ∑ k : Fin n,
      (if k.val < i.val then jump (edges v k) j else 0) = (one (v i) j).val := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have he : ∀ k : Fin n, (if k.val < i.succ.val then jump (edges v k) j else 0) =
        (if k.val < i.castSucc.val then jump (edges v k) j else 0) +
        (if k = i then jump (edges v k) j else 0) := by
      intro k
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      split_ifs <;> omega
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← add_assoc, ih,Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    simp only [one,jump,edges]
    split_ifs <;> norm_num [*]

theorem actual (v : Fin (n+1) → V) (τ : Fin n → ℝ) (i : Fin n) :
    time (line v τ) i = τ i := by
  simp [line,time,place,i.isLt]

theorem before (v : Fin (n+1) → V) {τ : Fin n → ℝ} (ht : StrictMono τ)
    (i : Fin n) (j : V) :
    raw (line v τ) (time (line v τ) i) j = (one (v i.castSucc) j).val := by
  rw [← jumps]
  unfold raw
  change ((one (v 0) j).val : ℤ) + ∑ k : Fin n,
    (if time (line v τ) k < time (line v τ) i then jump (edges v k) j else 0) = _
  simp only [actual,ht.lt_iff_lt,Fin.lt_def,Fin.val_castSucc]

theorem valid (v : Fin (n+1) → V) (hc : v (Fin.last n) = v 0)
    (he : ∀ k : Fin n, v k.castSucc ≠ v k.succ) {τ : Fin n → ℝ}
    (ht : StrictMono τ) (hu : ∀ i, τ i ∈ Ioo 0 1) : legal (line v τ) := by
  refine ⟨fun i => ⟨(actual v τ i).symm ▸ hu i, he i⟩,
    fun i k h => ht.injective ((actual v τ i).symm.trans (h.trans (actual v τ k))), fun j => ?_, fun i j => ?_⟩
  · have h := jumps v j (Fin.last n)
    simp only [Fin.val_last, Fin.is_lt, ↓reduceIte,hc] at h
    unfold raw
    change ((one (v 0) j).val : ℤ) + ∑ k : Fin n,
      (if time (line v τ) k < 1 then jump (edges v k) j else 0) = (one (v 0) j).val
    simpa only [actual,fun k => (hu k).2,↓reduceIte] using h
  · rw [before v ht (i : Fin n)]
    simp only [mem_Icc]
    omega

variable [Fintype V]

theorem support {β : ℝ} (hβ : 0 < β) (t : V × V → ℝ) (U : State V 1 → ℝ)
    (v : Fin (n+1) → V) (hc : v (Fin.last n) = v 0)
    (he : ∀ k : Fin n, v k.castSucc ≠ v k.succ) (ha : ∀ k, t (edges v k) ≠ 0)
    {τ : Fin n → ℝ} (ht : StrictMono τ) (hu : ∀ i, τ i ∈ Ioo 0 1) :
    single 1 β t U (line v τ) ≠ 0 := by
  have hl := valid v hc he ht hu
  have hn : number (line v τ) = 1 := by
    change ∑ j, (one (v 0) j).val = 1
    simp [one,apply_ite Fin.val]
  rw [single,ite_eq_left (And.intro hl hn)]
  refine mul_ne_zero (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun i _ =>
    div_ne_zero (mul_ne_zero (mul_ne_zero hβ.ne' (ha i)) ?_) (rate_pos ..).ne')
  have hb : occ (line v τ) (v (Fin.castSucc (n := n) i)) (time (line v τ) i) = 1 := by
    rw [occ_eq_raw hl, before v ht i]
    simp [one]
  exact (Real.sqrt_pos.mpr (mul_pos (show 0 < occ (line v τ) (v (Fin.castSucc (n := n) i)) (time (line v τ) i) by
    rw [hb]; norm_num) (add_pos_of_nonneg_of_pos (occ_nonneg ..) one_pos))).ne'

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem loop {β : ℝ} (hβ : 0 < β) (t : V × V → ℝ) (U : State V 1 → ℝ)
    (a : V × V → ℤ) (v : Fin (n+1) → V) (hc : v (Fin.last n) = v 0)
    (he : ∀ k : Fin n, v k.castSucc ≠ v k.succ) (ha : ∀ k, t (edges v k) ≠ 0) :
    reachable 1 β t U a (∑ k, a (edges v k)) := by
  apply ordered_positive (rate_pos ..) (one (v 0),edges v)
  intro τ ht hu
  change sector 1 β t U a _ (line v τ) ≠ 0
  rw [sector,ite_eq_left (show winding a (line v τ) = ∑ k, a (edges v k) from rfl)]
  exact support hβ t U v hc he ha ht hu

theorem bounce {β : ℝ} (hβ : 0 < β) (t : V × V → ℝ) (U : State V 1 → ℝ)
    {i j : V} (h : i ≠ j) (ht : t (i,j) ≠ 0) (hr : t (j,i) ≠ 0) :
    moving 1 β t U := by
  let v := fun k : Fin (2+1) => if k.val = 1 then j else i
  apply ordered_positive (rate_pos ..) (one (v 0),edges v)
  intro τ hs hu
  have he : ∀ k : Fin 2, v k.castSucc ≠ v k.succ := by
    intro k
    fin_cases k <;> simp [v,h,h.symm]
  have ha : ∀ k, t (edges v k) ≠ 0 := by
    intro k
    fin_cases k <;> simp [v,edges,ht,hr]
  exact ⟨support hβ t U v rfl he ha hs hu, show 2 ≠ (0:ℕ) by decide⟩

end Walk
end Ohmic
