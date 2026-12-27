module

public import Ohmic.LevelContraction

/-! Uniqueness for the time-dependent number-basis initial-value problem. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

variable {a : ℝ} {r : ℝ → ℝ}

variable {x y : ℝ → ℕ → ℝ}

theorem driven.sub (hx : driven a r x) (hy : driven a r y) :
    driven a r (fun t n => x t n - y t n) := by
  intro n
  apply ((hx n).sub (hy n)).change
  intro t _
  have hv : prev (fun i => x t i - y t i) n = prev (x t) n - prev (y t) n := by
    cases n <;> simp [prev]
  rw [square,square,square,hv]
  ring

theorem bounded.sub (hx : bounded x) (hy : bounded y) :
    bounded (fun t n => x t n - y t n) := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  refine ⟨2*(C+D),fun t ht n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (hC t ht n) (hD t ht n)) (by norm_num : (0:ℝ) ≤ 2))
  simp only [mass,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [weight]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.factorial)
    (sq_nonneg (x t i + y t i))]

theorem driven.unique (hx : driven a r x) (hy : driven a r y)
    (ha : 0 < a) (bx : bounded x) (by' : bounded y) (h₀ : x 0 = y 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : x t = y t := by
  funext i
  let z := fun t n => x t n - y t n
  have hi : ∀ n, mass (z 0) n ≤ 0 := by simp [z,mass,weight,h₀]
  have he := (hx.sub hy).contraction ha (bx.sub by') hi ht (i+1)
  have hs : weight (z t) i ≤ mass (z t) (i+1) :=
    Finset.single_le_sum (fun j _ => weight_nn _ j) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hz := le_antisymm (hs.trans he) (weight_nn _ _)
  have hn : (i.factorial:ℝ) ≠ 0 := by positivity
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hn))

def solves (a : ℝ) (r : ℝ → ℝ) (A : ℝ → ℕ → ℕ → ℝ) :=
  ∀ j, driven a r (fun t => A t j) ∧ bounded (fun t => A t j) ∧
    ∀ n, A 0 j n = if n = j then 1 else 0

theorem solves.unique {A B : ℝ → ℕ → ℕ → ℝ} (hx : solves a r A) (hy : solves a r B)
    (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : A t = B t := by
  funext j
  exact (hx j).1.unique (hy j).1 ha (hx j).2.1 (hy j).2.1
    (funext fun n => ((hx j).2.2 n).trans ((hy j).2.2 n).symm) ht

end Ohmic.Level
