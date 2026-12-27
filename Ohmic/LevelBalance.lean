module

public import Ohmic.LevelElements

/-! Factorization after restoring the orthonormal number basis. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real

def factor (j n : ℕ) := √((n.factorial : ℝ) / (j.factorial : ℝ))

theorem piece_sq (q b p : ℝ) {j n k : ℕ} (hj : k ≤ j) (hn : k ≤ n) :
    (factor j n * piece q b p j n k)^2 =
    term q (b^2) j (j-k) * term q (p^2) n (n-k) := by
  rw [mul_pow,factor,Real.sq_sqrt (by positivity)]
  simp only [piece,hn,ite_true,term,coef,Nat.choose_symm hj,Nat.choose_symm hn,
    Nat.sub_sub_self hj,Nat.sub_sub_self hn,Nat.cast_choose ℝ hj,Nat.cast_choose ℝ hn,
    ← pow_mul, Nat.mul_comm 2 (j-k),Nat.mul_comm 2 (n-k)]
  field_simp
  ring

theorem shifted (q b : ℝ) {d : ℝ} (hd : 0 < d) {j k : ℕ} (hj : k ≤ j) :
    term (d^2*q) (b^2) j (j-k) =
      (d^j)^2 * term q ((b/d)^2) j (j-k) := by
  have he : d^j = d^k * d^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hj]
  simp only [term,coef,Nat.sub_sub_self hj,mul_pow,div_pow,he]
  field_simp
  ring

end Ohmic.Level
