module

public import Ohmic.Winding
public import Mathlib.Analysis.Matrix.Order

/-! Principal minors are positive exactly on reachable sectors for an active bath. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Section

open Classical



def principal (K : ℤ → ℤ → ℝ) (S : Finset ℤ) : Matrix S S ℝ :=
  Matrix.of fun i j => K i j

variable (K : ℤ → ℤ → ℝ) (S : Finset ℤ)

def extend (c : S → ℝ) (j : ℤ) := if h : j ∈ S then c ⟨j,h⟩ else 0

theorem quadratic (c : S → ℝ) :
    star c ⬝ᵥ (principal K S).mulVec c = quad K S (extend S c) := by
  have he (i : S) : c i = extend S c i := by simp [extend]
  unfold quad
  rw [← Finset.sum_coe_sort S]
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,principal,Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun j _ => by rw [he i,he j]; ring

def conclusion (K : ℤ → ℤ → ℝ) (S : Finset ℤ) (R : ℤ → Prop) (H : Prop) : Prop :=
  (principal K S).PosSemidef ∧ 0 ≤ (principal K S).det ∧
  (H → ((principal K S).PosDef ↔ ∀ w ∈ S, R w) ∧
    (0 < (principal K S).det ↔ ∀ w ∈ S, R w))

theorem classify {R : ℤ → Prop} {H : Prop}
    (hs : ∀ i j, K i j = K j i)
    (hn : ∀ c, 0 ≤ quad K S c)
    (hp : H → ∀ c, (∃ i ∈ S, R i ∧ c i ≠ 0) → 0 < quad K S c)
    (hz : ∀ i, ¬R i → ∀ j, K i j = 0) : conclusion K S R H := by
  have hm : (principal K S).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by simp [principal,hs (j:ℤ) i]
  have h : (principal K S).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hm,fun c => by rw [quadratic]; exact hn _⟩
  refine ⟨h,h.det_nonneg,fun hh => ?_⟩
  have hd (ha : ∀ i ∈ S, R i) : (principal K S).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hm,?_⟩
    intro c hc
    rw [quadratic]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    refine hp hh _ ⟨i,i.property,ha i i.property,?_⟩
    simpa [extend] using hi
  have he (ha : 0 < (principal K S).det) (i : ℤ) (hi : i ∈ S) : R i := by
    by_contra hh'
    exact ha.ne' (Matrix.det_eq_zero_of_row_eq_zero ⟨i,hi⟩ (fun j => hz i hh' j))
  exact ⟨⟨fun h => he h.det_pos,hd⟩,he,fun h => (hd h).det_pos⟩

end Ohmic.Section
