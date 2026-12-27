module

public import Ohmic.SliceSeries
public import Ohmic.WindTwist

/-! The signed single-species trace in a nonempty sector is strictly positive at every twist. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

variable [MeasurableSpace V] [MeasurableSingletonClass V] (N : ℕ)

theorem integrate :
    (∫ x, observable D N x ∂paths V M (rate M D.β D.t)) =
      ∑ m : State V M with sector m = N, ∑' k, continuousTerm D m k := by
  have h : BM (observable D N) := Fourier.cb N D.β D.t D.U D.a D.θ
  rw [paths,integral_sum_measure (h.int (paths V M (rate M D.β D.t))),
    ← (hasSum_sum (s := univ.filter (fun m : State V M => sector m = N))
      (fun m _ => (term_summable D m).hasSum)).tsum_eq]
  refine tsum_congr fun k => ?_
  have hp := rate_pos M D.β D.t
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (place_meas _).aemeasurable h.meas.aestronglyMeasurable,clocks,
    integral_prod _ ((h.comp (place_meas k)).int _),integral_count,Fintype.sum_prod_type,
    mul_sum,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hn : sector m = N
  · rw [ite_eq_left hn,continuousTerm,hn]
    rfl
  have hz (l : Fin k → V × V) (u : Fin k → ℝ) :
      observable D N (place k ((m,l),u)) = 0 := by
    have hN : number (place k ((m,l),u)) ≠ N := hn
    simp [observable,single,hN]
  simp [hz,hn]

theorem positive (ht : ∀ e, D.t e.swap = D.t e) (ha : ∀ e, D.a e.swap = -D.a e)
    (hm : ∃ m : State V M, sector m = N) :
    0 < ∫ x, observable D N x ∂paths V M (rate M D.β D.t) := by
  rw [integrate]
  obtain ⟨m,hm⟩ := hm
  exact sum_pos (fun s _ => (Real.exp_pos _).trans_le (lower D ht ha s))
    ⟨m,mem_filter.mpr ⟨mem_univ _,hm⟩⟩

end Ohmic.Slice
