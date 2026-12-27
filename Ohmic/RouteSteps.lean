module

public import Ohmic.Reach
public import Ohmic.Conservation

/-! Finite ordered hops characterize the support of a continuous-time path. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Route

open Classical

variable {V : Type} {M n N : ℕ} {β : ℝ} {t : V × V → ℝ}
variable {m : State V M} {e : Fin n → V × V}

def legalSteps [Fintype V] (N : ℕ) (t : V × V → ℝ)
    (m : State V M) (e : Fin n → V × V) : Prop :=
  (∑ j, (m j).val) = N ∧ (∀ i, (e i).1 ≠ (e i).2 ∧ t (e i) ≠ 0) ∧
  (∀ j, ∑ i, jump (e i) j = 0) ∧ ∀ (i : Fin n) (j : V),
    (m j).val + ∑ k, (if k < i then jump (e k) j else 0) ∈ Icc (0:ℤ) M

theorem boson_pos {x : Line V M} (h : legal x) (i : Fin x.1.n) : 0 < boson x i := by
  obtain ⟨s,hs⟩ := post h i
  have hx := (raw_bounds h s (x.1.edge i).1).1
  rw [hs,jump,ite_eq_right (h.1 i).2.symm,ite_eq_left rfl] at hx
  have hv : 0 < occ x (x.1.edge i).1 (time x i) := by
    rw [occ_eq_raw h]
    exact_mod_cast (show 0 < raw x (time x i) (x.1.edge i).1 by omega)
  exact Real.sqrt_pos.mpr (mul_pos hv (add_pos_of_nonneg_of_pos (occ_nonneg ..) one_pos))

variable [Fintype V]

theorem supported (hβ : 0 < β) (U : State V M → ℝ) (x : Line V M) :
    single N β t U x ≠ 0 ↔ legal x ∧ number x = N ∧ ∀ i, t (x.1.edge i) ≠ 0 := by
  rw [single]
  split
  · rename_i g
    refine ⟨fun hx => ⟨g.1,g.2,fun i => ?_⟩,fun h => ?_⟩
    · have hh := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)) i (Finset.mem_univ _)
      intro ht
      exact hh (by rw [ht]; simp)
    exact mul_ne_zero (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (mul_ne_zero (mul_ne_zero hβ.ne' (h.2.2 i)) (boson_pos g.1 i).ne')
        (rate_pos ..).ne')
  · rename_i g
    tauto

def sample (m : State V M) (e : Fin n → V × V) (τ : Fin n → ℝ) : Line V M :=
  place n ((m,e),τ)

omit [Fintype V] in
theorem at_clock (τ : Fin n → ℝ) (i : Fin n) :
    time (sample m e τ) i = τ i := by
  simp [time,sample,place,i.isLt]

theorem realizes (hβ : 0 < β) (U : State V M → ℝ) (h : legalSteps N t m e)
    {τ : Fin n → ℝ} (hτ : StrictMono τ) (hu : ∀ i, τ i ∈ Ioo 0 1) :
    single N β t U (sample m e τ) ≠ 0 := by
  have hc (i : Fin n) : time (sample m e τ) i = τ i := at_clock _ _
  rw [supported hβ]
  refine ⟨⟨fun i => ⟨(hc i).symm ▸ hu i, (h.2.1 i).1⟩,
    fun i j g => hτ.injective ((hc i).symm.trans (g.trans (hc j))),
    fun j => ?_, fun i j => ?_⟩, h.1, fun i => (h.2.1 i).2⟩
  · change ((m j).val:ℤ) + ∑ k : Fin n,
      (if time (sample m e τ) k < 1 then jump (e k) j else 0) = (m j).val
    simp only [hc, fun k => (hu k).2,↓reduceIte,h.2.2.1 j,add_zero]
  · change ((m j).val:ℤ) + ∑ k : Fin n,
      (if time (sample m e τ) k < time (sample m e τ) (i : Fin n) then jump (e k) j else 0) ∈ _
    rw [hc (i : Fin n)]
    have he (k : Fin n) : (if time (sample m e τ) k < τ i then jump (e k) j else 0) =
        (if k < i then jump (e k) j else 0) :=
      if_congr ((congrArg (· < τ i) (hc k)).to_iff.trans hτ.lt_iff_lt) rfl rfl
    rw [Finset.sum_congr rfl (fun k _ => he k)]
    exact h.2.2.2 i j

end Ohmic.Route
