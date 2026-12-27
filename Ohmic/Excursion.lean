module

public import Ohmic.Elastic

/-! The action controls independent within-block charge tests even on open paths. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {I V K : Type} [Fintype I] [Fintype V] [Fintype K]

theorem integer_sep {a b : ℤ} (h : a ≠ b) : 1 ≤ ((a : ℝ) - b) ^ 2 := by
  rcases lt_or_gt_of_ne h with h|h
  · have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    nlinarith
  have hh : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
  nlinarith

theorem distinct (a b : V → ℤ) :
    bit (a ≠ b) ≤ ∑ v, ((a v:ℝ) - b v)^2 := by
  by_cases h : a = b
  · simp [bit,h]
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h
  rw [bit_true h]
  exact (integer_sep hv).trans (single_le_sum (f:=fun i => ((a i:ℝ) - b i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ v))

theorem detour (a b c : V → ℤ) :
    bit (a ≠ b) ≤ bit (a ≠ c) + bit (b ≠ c) := by
  by_cases he : a = c
  · rw [he,bit_false (not_not.mpr (rfl : c = c)),zero_add,(ne_comm : c ≠ b ↔ b ≠ c)]
  rw [bit_true he]
  exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))

def mismatch (z : I → V → ℤ) :=
  mean fun i => mean fun j => bit (z i ≠ z j)

def influence (w C : ℝ) (t : I → ℝ) (z : I → V → ℤ) :=
  ∑ v, action w C t (line z v)

theorem controls {w C : ℝ} {t : I → ℝ} (hw : 0 < w) (hu : w < 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (z : I → V → ℤ) :
    C^2/4 * mismatch z ≤ influence w C t z := by
  have hd := mean_mono fun i => mean_mono fun j => distinct (z i) (z j)
  have he : mean (fun i => mean (fun j => ∑ v, ((z i v : ℝ)-z j v)^2)) =
      ∑ v, mean (fun i => mean (fun j => (line z v i-line z v j)^2)) := by
    simp only [← average_sum,line]
  rw [he] at hd
  have hx := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C^2/4)
  rw [mul_sum] at hx
  exact hx.trans (sum_le_sum fun v _ => action_lower hw hu ht _)

variable [Nonempty I] [Nonempty K]

theorem split_interval (z : K × I → V → ℤ) :
    mean (fun k => mismatch (fun i => z (k,i))) ≤ 2 * mismatch z := by
  let d (x : K × I) := mean (fun y => bit (z x ≠ z y))
  have h (k : K) (i j : I) :
      bit (z (k,i) ≠ z (k,j)) ≤ d (k,i) + d (k,j) := by
    unfold d
    rw [← avg_add]
    exact mean_lower fun y => detour _ _ _
  have he := mean_mono fun k => mean_mono fun i => mean_mono fun j => h k i j
  simp only [avg_add,mean_const] at he
  rw [two_mul,mismatch,avg_pair]
  exact he

theorem local_controls {w C : ℝ} {t : K × I → ℝ} (hw : 0 < w) (hu : w < 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (z : K × I → V → ℤ) :
    C^2/8 * mean (fun k => mismatch (fun i => z (k,i))) ≤ influence w C t z := by
  have hh := mul_le_mul_of_nonneg_left (split_interval z) (by positivity : 0 ≤ C^2/8)
  exact hh.trans (le_trans (le_of_eq (by ring)) (controls (C:=C) hw hu ht z))

end Clock

end Phase
end Ohmic
