module

public import Ohmic.ReverseMix
public import Ohmic.ReverseClock

/-! Simultaneous winding reversal and the competing diagonal bounds. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Reverse

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

open Bath

theorem field_rev (hβ : 0 ≤ β) (common : Bool) {x y : Line V M} (hx : legal x) (hy : legal y) :
    influence common β u ρ (rev x,rev y) = influence common β u ρ (x,y) := by
  let r := if common then (1:ℝ) else -1
  have hm (x y : Line V M) : BM (fun i : Index V => (signal (x,i) + r * signal (y,i))^2) :=
    ((signalBM.sect x).add ((BM.const r).mul (signalBM.sect y))).pow 2
  rw [influence,influence,overlap_rev hx hy,bathIntegral β ρ (hm _ _) hβ,
    bathIntegral β ρ (hm _ _) hβ]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (mix_preserved β (ρ j)).integral_comp']
  apply integral_congr_ae
  filter_upwards [signal_ae β (ρ j) hx j,signal_ae β (ρ j) hy j] with q hx' hy'
  rw [hx',hy']

variable {t a}

theorem response_rev (hβ : 0 ≤ β) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (common : Bool) (b c : ℤ → ℝ) :
    response common N β u ρ t U a b c =
    response common N β u ρ t U a (fun w => b (-w)) (fun w => c (-w)) := by
  unfold response form
  rw [reflect_pair]
  apply integral_congr_ae
  filter_upwards with p
  simp only [wind _ ha,amplitude ht U]
  have h (x : Line V M) (hx : single N β t U x ≠ 0) : legal x := by
    by_contra hh
    exact hx (by simp [single,hh])
  by_cases hx : single N β t U p.1 = 0
  · simp [hx]
  by_cases hy : single N β t U p.2 = 0
  · simp [hy]
  rw [field_rev β u ρ hβ common (h _ hx) (h _ hy)]

theorem coeff (hβ : 0 ≤ β) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (common : Bool) (w v : ℤ) :
    Mwind common N β u ρ t U a (-w) (-v) = Mwind common N β u ρ t U a w v := by
  have h := response_rev N β u ρ U hβ ht ha common
    (fun z => if z = -w then 1 else 0) (fun z => if z = -v then 1 else 0)
  simpa only [response,neg_inj,ite_mul,one_mul,zero_mul,Mwind] using! h

theorem diagonal (hβ : 0 < β) (hu : u ≤ 0)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (w : ℤ) :
    |Mwind false N β u ρ t U a w (-w)| ≤ Mwind false N β u ρ t U a w w := by
  have hh := gram_CS N β u ρ t U a hβ hu w (-w)
  rw [coeff N β u ρ U hβ.le ht ha,← sq] at hh
  have hn := gram_psd N β u ρ t U a hβ hu {w} (fun _ => 1)
  simp only [quad,Finset.sum_singleton,one_mul] at hn
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hh) hn

theorem counter {W : State V 1 → ℝ} (hβ : 0 < β) (hu : 0 ≤ u)
    (hn : Fintype.card V = 2*N) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = W m)
    (w : ℤ) :
    |Mwind true N β u ρ t W a w w| ≤ Mwind true N β u ρ t W a w (-w) := by
  have he := counter_identity β u ρ hn ht ha hw w (-w)
  rw [neg_neg] at he
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _),counter_identity β u ρ hn ht ha hw]
  exact mul_le_mul_of_nonneg_left
    (diagonal N β (-u) ρ W hβ (neg_nonpos.mpr hu) ht ha w) (Real.exp_pos _).le

end Ohmic.Reverse
