module

public import Ohmic.BoseMass
public import Ohmic.IdleGas

/-! No auxiliary current values enter a closed trace or a one- or two-boson source. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter} {k : ℕ}

def support (q : V × Bool → ℤ) := ∀ i, |q i| ≤ 1

def term (m : Matter) (q : V × Bool → ℤ) (l : Events E) :=
  weight H A m l * bit (D A l + q = 0)

def mass (m : Matter) (q : V × Bool → ℤ) := ∑' l, term H A m q l

omit [Fintype V] [DecidableEq V] in
theorem zero_source : support (V:=V) 0 := by intro i; simp

omit [Fintype V] [DecidableEq V] in
theorem has_limit {q : V × Bool → ℤ} (hq : support q) {l : Events E}
    (hc : D A l + q = 0) (v : V) : limited A v (j l) := by
  intro s
  change |D A l (v,s)| ≤ 1
  rw [eq_neg_of_add_eq_zero_left hc,Pi.neg_apply,abs_neg]
  exact hq _

theorem term_eq (hw : Wires H A) (hm : m.Proper) {q : V × Bool → ℤ} (hq : support q)
    (l : Events E) :
    term H A m q l = normal V m * (p H A m l * bit (D A l + q = 0)) := by
  by_cases hc : D A l + q = 0
  · rw [term,weight_eq H A hw hm l (has_limit A hq hc),mul_assoc]
  simp [term,bit,hc]

theorem sector_weight (hw : Wires H A) (hm : m.Proper) {q : V × Bool → ℤ} (hq : support q) :
    Weight (term H A m q) := by
  have h := (p_weight H A hm).mask (fun l => D A l + q = 0)
  refine ⟨fun l => ?_,?_⟩
  · rw [term_eq H A hw hm hq]
    exact mul_nonneg (normal_pos hm).le (h.nn l)
  · exact (h.sum.mul_left (normal V m)).congr fun l => (term_eq H A hw hm hq l).symm

theorem integrable_fixed (hm : m.Proper) (l : Listing E k) :
    Integrable (fixed H A m l) (cubeTime k) := by
  have he := (times_ae k).mono fun _ => fixed_converges H A hm 1 l
  have hs := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((measurable_of_countable (sample (factors H A m) l)).comp
      (tags_meas 1 (n+1) k)).aestronglyMeasurable) he
  apply (integrable_const (1:ℝ)).mono' hs
  filter_upwards [he] with u hu
  apply le_of_tendsto hu.norm
  refine .of_forall fun n => ?_
  have hv := sample_bound H A hm l (tags 1 (n+1) u)
  exact (Real.norm_of_nonneg hv.1).trans_le hv.2

theorem integrable (hw : Wires H A) (hm : m.Proper) {q : V × Bool → ℤ} (hq : support q)
    (l : Events E) (hc : D A l + q = 0) :
    Integrable (fun u => ∏ v, siteTrace H A m v l.2 u) (cubeTime l.1) := by
  simp only [fixed_eq H A hw hm _ _ (has_limit A hq hc)]
  exact (integrable_fixed H A hm l.2).const_mul _

end Micro

end Clock.Dyson

end Phase
end Ohmic
