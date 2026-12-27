module

public import Ohmic.Scalars
public import Ohmic.Spectrum

/-! The measure on observation coordinates for independent site baths. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

open Classical
namespace Bath

variable {V : Type} [Fintype V] [MeasurableSpace V]

/-- The factors β/2 and the two orientations of the normalized oscillator give
the conventional 1/4 in the double integral of the symmetrized thermal kernel. -/
def bath (β : ℝ) (ρ : V → Measure ℝ) : Measure (Index V) :=
  ENNReal.ofReal (β/2) • Measure.sum fun j => (mix β (ρ j)).map (Prod.mk j)

def ghost (V : Type) [MeasurableSpace V] : Measure (Index V) :=
  (Measure.count.prod unitTime).map (fun q : V × ℝ => (q.1,q.2,(-1:ℝ)))

def extended (β u : ℝ) (ρ : V → Measure ℝ) : Measure (Index V) :=
  bath β ρ + ENNReal.ofReal (-(β*u)/2) • ghost V

variable (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]

instance bathFinite : IsFiniteMeasure (bath β ρ) := by
  rw [isFiniteMeasure_iff, bath, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance ghostFinite : IsFiniteMeasure (ghost V) := by
  unfold ghost
  infer_instance

instance extendedFinite : IsFiniteMeasure (extended β u ρ) := by
  rw [isFiniteMeasure_iff, extended, add_apply, smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem pos_time {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) :
    0 < unitTime (Ioo a b) := by
  rw [unitTime, Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left
    (Ioo_subset_Ioo ha hb),Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

variable [MeasurableSingletonClass V]

omit [∀ j, IsFiniteMeasure (ρ j)] in
theorem full_at (hβ : 0 < β) {j : V} (hρ : 0 < ρ j univ) : ActiveAt (bath β ρ) j := by
  intro a b c d ha hab hb hc hcd hd
  rw [bath, smul_apply,smul_eq_mul,Measure.sum_apply_of_countable]
  apply pos_iff_ne_zero.mpr
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
  apply ne_of_gt
  apply lt_of_lt_of_le _ (le_tsum _ j)
  rw [Measure.map_apply measurable_prodMk_left
    ((measurableSet_singleton _).prod (measurableSet_Ioo.prod measurableSet_Ioo))]
  have e : (Prod.mk j : ℝ × ℝ → Index V) ⁻¹' ({j} ×ˢ Ioo a b ×ˢ Ioo c d) =
      Ioo a b ×ˢ Ioo c d := by ext; simp
  rw [e]
  exact active _ _ hρ measurableSet_Ioo measurableSet_Ioo
    (pos_time ha hab hb) (pos_time hc hcd hd)

omit [∀ j, IsFiniteMeasure (ρ j)] in
theorem full (hβ : 0 < β) (hρ : ∀ j, 0 < ρ j univ) : FullBath (bath β ρ) :=
  fun _ => full_at β ρ hβ (hρ _)

omit [∀ j, IsFiniteMeasure (ρ j)] in
theorem full_extended (hβ : 0 < β) (hρ : ∀ j, 0 < ρ j univ) : FullBath (extended β u ρ) := by
  intro j a b c d ha hab hb hc hcd hd
  rw [extended,add_apply]
  exact (full β ρ hβ hρ j a b c d ha hab hb hc hcd hd).trans_le le_self_add

omit [MeasurableSingletonClass V] in
theorem bathIntegral {F : Index V → ℝ} (hF : BM F) (hβ : 0 ≤ β) :
    ∫ i, F i ∂bath β ρ =
    (β/2) * ∑ j, ∫ q, F (j,q) ∂mix β (ρ j) := by
  rw [bath, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_sum_measure (hF.int _), tsum_fintype]
  simp_rw [integral_map_of_stronglyMeasurable measurable_prodMk_left hF.meas.stronglyMeasurable]

omit [MeasurableSingletonClass V] [Fintype V] in
theorem ghostIntegral {F : Index V → ℝ} (hF : BM F) :
    ∫ i, F i ∂ghost V = ∫ q, F (q.1,q.2,(-1:ℝ)) ∂(Measure.count.prod unitTime) := by
  rw [ghost,integral_map_of_stronglyMeasurable (by fun_prop) hF.meas.stronglyMeasurable]

theorem ohmicFinite {α ωc : ℝ} (ha : 0 ≤ α) (hc : 0 < ωc) :
    IsFiniteMeasure (ohmic α ωc) :=
  ⟨by rw [ohmic_mass ha hc]; exact ENNReal.ofReal_lt_top⟩

theorem ohmic_active {α ωc : ℝ} (ha : 0 < α) (hc : 0 < ωc) :
    0 < ohmic α ωc univ := by
  rw [ohmic_mass ha.le hc]
  exact ENNReal.ofReal_pos.mpr (by positivity)

end Bath
end Ohmic
