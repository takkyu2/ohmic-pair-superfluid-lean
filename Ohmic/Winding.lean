module

public import Ohmic.Model

/-! Winding-resolved finite sections and untruncated winding insertions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical Bath

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem response_psd (hβ : 0 ≤ β) (hu : u ≤ 0) (b : ℤ → ℝ)
    (hb : BM (fun x => b (winding a x) * single N β t U x)) :
    0 ≤ response false N β u ρ t U a b b := by
  rw [response, gram_identity β u ρ hβ hu]
  exact Gram.psd signalBM (hb.mul (dressBM ..))

theorem response_strict (hβ : 0 < β) (hu : u ≤ 0) (hρ : ∀ j, 0 < ρ j univ)
    (b : ℤ → ℝ) (hb : BM (fun x => b (winding a x) * single N β t U x))
    (w : ℤ) (hw : reachable N β t U a w) (hc : b w ≠ 0) :
    0 < response false N β u ρ t U a b b := by
  rw [response, gram_identity β u ρ hβ.le hu]
  refine Sample.strict (full_extended β u ρ hβ hρ) hβ N t U a b
    (dress_pos β u) (hb.mul (dressBM ..)) (fun _ => rfl) ?_
  refine lt_of_lt_of_le hw (measure_mono ?_)
  intro x hx
  change sector N β t U a w x ≠ 0 at hx
  unfold sector at hx
  split at hx
  · rename_i h
    exact mul_ne_zero (mul_ne_zero (h.symm ▸ hc) hx) (dress_pos _ _ _).ne'
  · contradiction

def cut (S : Finset ℤ) (c : ℤ → ℝ) (w : ℤ) := if w ∈ S then c w else 0

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem split_sectors (S : Finset ℤ) (c : ℤ → ℝ) :
    (fun x => cut S c (winding a x) * single N β t U x) =
    fun x => ∑ w ∈ S, c w * sector N β t U a w x := by
  funext x
  simp only [sector,mul_ite,mul_zero,Finset.sum_ite_eq,cut,ite_mul,zero_mul]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem cutBM (S : Finset ℤ) (c : ℤ → ℝ) :
    BM (fun x => cut S c (winding a x) * single N β t U x) := by
  rw [split_sectors]
  exact BM.sum S (u := fun w x => c w * sector N β t U a w x)
    (fun w _ => (BM.const _).mul (sectorBM ..))

theorem quad_as_response (d : Bool) (S : Finset ℤ) (c : ℤ → ℝ) :
    quad (Mwind d N β u ρ t U a) S c =
      response d N β u ρ t U a (cut S c) (cut S c) := by
  let h := influenceBM (M := M) β u ρ d
  let g := fun w x => c w * sector N β t U a w x
  have hg : ∀ w ∈ S, BM (g w) := fun w _ => (BM.const _).mul (sectorBM ..)
  unfold response
  rw [split_sectors, form_sum_left S h hg (BM.sum S hg)]
  unfold quad
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [form_sum_right S h (hg w hw) hg]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold g Mwind
  rw [form_smul_left,form_smul_right,mul_assoc]

theorem gram_psd (hβ : 0 < β) (hu : u ≤ 0) (S : Finset ℤ) (c : ℤ → ℝ) :
    0 ≤ quad (Mwind false N β u ρ t U a) S c := by
  rw [quad_as_response]
  exact response_psd N β u ρ t U a hβ.le hu _ (cutBM ..)

theorem gram_pd (hβ : 0 < β) (hu : u ≤ 0) (hρ : ∀ j, 0 < ρ j univ)
    (S : Finset ℤ) (c : ℤ → ℝ)
    (h : ∃ w ∈ S, reachable N β t U a w ∧ c w ≠ 0) :
    0 < quad (Mwind false N β u ρ t U a) S c := by
  obtain ⟨w,hw,hr,hc⟩ := h
  rw [quad_as_response]
  apply response_strict N β u ρ t U a hβ hu hρ _ (cutBM ..) w hr
  simpa [cut,hw] using hc

theorem gram_CS (hβ : 0 < β) (hu : u ≤ 0) (w v : ℤ) :
    Mwind false N β u ρ t U a w v ^ 2 ≤
    Mwind false N β u ρ t U a w w * Mwind false N β u ρ t U a v v := by
  simp only [Mwind, gram_identity β u ρ hβ.le hu]
  exact Gram.CS signalBM ((sectorBM ..).mul (dressBM ..)) ((sectorBM ..).mul (dressBM ..))

theorem wind_nonneg (hβ : 0 < β) (hu : u ≤ 0) :
    0 ≤ response false N β u ρ t U a Int.cast Int.cast := by
  apply response_psd N β u ρ t U a hβ.le hu
  simpa using momentBM N β t U a 1 (by decide)

theorem wind_pos (hβ : 0 < β) (hu : u ≤ 0) (hρ : ∀ j, 0 < ρ j univ)
    (h : ∃ w, reachable N β t U a w ∧ w ≠ 0) :
    0 < response false N β u ρ t U a Int.cast Int.cast := by
  obtain ⟨w,hw,hne⟩ := h
  exact response_strict N β u ρ t U a hβ hu hρ _
    (by simpa using momentBM N β t U a 1 (by decide)) w hw (by exact_mod_cast hne)

end Ohmic
