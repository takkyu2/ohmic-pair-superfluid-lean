module

public import Ohmic.RouteSteps
public import Mathlib.Data.Fin.Tuple.Sort

/-! Positive total variation is equivalent to one legal finite ordered word. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Route

open Classical

variable {V : Type} [Fintype V] {M N : ℕ} {β : ℝ} {t : V × V → ℝ}

theorem ordered (hβ : 0 < β) {U : State V M → ℝ} {x : Line V M}
    (hx : single N β t U x ≠ 0) :
    ∃ σ : Equiv.Perm (Fin x.1.n), legalSteps N t x.1.start (x.1.edge ∘ σ) := by
  obtain ⟨hl,hn,ht⟩ := (supported hβ U x).mp hx
  let σ := Tuple.sort (time x)
  have h : StrictMono (time x ∘ σ) := (Tuple.monotone_sort (time x)).strictMono_of_injective
    (hl.2.1.comp σ.injective)
  refine ⟨σ,hn, fun i => ⟨(hl.1 (σ i)).2,ht (σ i)⟩,fun j => ?_, fun i j => ?_⟩
  · have he := hl.2.2.1 j
    simp only [raw,fun i => (hl.1 i).1.2,↓reduceIte,add_eq_left] at he
    exact (Equiv.sum_comp σ (fun i => jump (x.1.edge i) j)).trans he
  · have hv := hl.2.2.2 (σ i) j
    unfold raw at hv
    rw [← Equiv.sum_comp σ (fun k => if time x k < time x (σ i) then jump (x.1.edge k) j else 0)] at hv
    have hv' (k : Fin x.1.n) : time x (σ k) < time x (σ i) ↔ k < i := h.lt_iff_lt
    simpa only [hv',Function.comp_apply] using hv

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem reach_iff (hβ : 0 < β) (U : State V M → ℝ) (a : V × V → ℤ) (w : ℤ) :
    reachable N β t U a w ↔
      ∃ (n : ℕ) (m : State V M) (e : Fin n → V × V),
        legalSteps N t m e ∧ ∑ i, a (e i) = w := by
  constructor
  · intro hr
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hr.ne'
    change sector N β t U a w x ≠ 0 at hx
    unfold sector at hx
    split at hx
    · rename_i hw
      obtain ⟨σ,hσ⟩ := ordered hβ hx
      exact ⟨_,_,_,hσ,(Equiv.sum_comp σ (fun i => a (x.1.edge i))).trans hw⟩
    exact False.elim (hx rfl)
  rintro ⟨n,m,e,h,rfl⟩
  apply ordered_positive (rate_pos ..) (m,e)
  intro τ ht hu
  change sector N β t U a _ (sample m e τ) ≠ 0
  rw [sector,ite_eq_left (show winding a (sample m e τ) = ∑ i, a (e i) from rfl)]
  exact realizes hβ U h ht hu

theorem move_iff (hβ : 0 < β) (U : State V M → ℝ) :
    moving N β t U ↔
      ∃ (n : ℕ) (m : State V M) (e : Fin n → V × V), legalSteps N t m e ∧ n ≠ 0 := by
  constructor
  · intro hr
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hr.ne'
    obtain ⟨σ,h⟩ := ordered hβ hx.1
    exact ⟨_,_,_,h,hx.2⟩
  rintro ⟨n,m,e,h,g⟩
  apply ordered_positive (rate_pos ..) (m,e)
  exact fun _ ht hu => ⟨realizes hβ U h ht hu,g⟩

end Ohmic.Route
