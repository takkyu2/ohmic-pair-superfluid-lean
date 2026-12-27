module

public import Ohmic.Arcs

/-! Strict positivity for an arbitrary real linear combination of winding sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

namespace Sample

variable {V : Type} {M : ℕ}

theorem cell_finite {n : ℕ} (i : Fin (n+1)) (j : V) :
    (range fun x : Line V M => cell x i j).Finite := by
  apply (Set.finite_range (fun p : Fin (M+1) × Fin (M+1) =>
    (p.1.val : ℝ) - p.2.val)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(state x _ j, state x _ j),rfl⟩

variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {μ : Measure (Line V M)} [IsFiniteMeasure μ]
    {ν : Measure (Index V)} [IsFiniteMeasure ν]

theorem cell_detect (hp : FullBath ν) {n : ℕ} (i : Fin (n+1)) (j : V) :
    Gram.Detect μ ν signal (fun x => cell x i j) := by
  apply detect hp j
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (show i.val + 1 ≤ n+1 by omega)
  · split
    · simp
    · rename_i hi
      refine ⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (by positivity), ?_⟩
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast i.isLt.le

theorem strict (hp : FullBath ν) {β : ℝ} (hβ : 0 < β) (N : ℕ) (t : V × V → ℝ)
    (U : State V M → ℝ) (a : V × V → ℤ) (b : ℤ → ℝ)
    {d : Line V M → ℝ} (hd : ∀ x, 0 < d x)
    {f : Line V M → ℝ} (hf : BM f)
    (he : ∀ x, f x = (b (winding a x) * single N β t U x) * d x)
    (hs : 0 < μ (Function.support f)) : 0 < form μ (gauss ν signal) f f := by
  refine Gram.strict (ι := fun n => Fin (n+1) × V) signalBM hf hs
    (fun n x p => cell (n := n) x p.1 p.2) (fun _ => read t a b)
    (fun _ p => cell_finite p.1 p.2) (fun _ p => cell_detect hp p.1 p.2) ?_
  intro x hx
  rw [he] at hx
  obtain ⟨hl,hx'⟩ := single_phase hβ (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
  filter_upwards [recover hl t a b] with n hn
  simp only [hn,he,phase_mul,hx',phase_pos (hd x),mul_one]

end Sample
end Ohmic
