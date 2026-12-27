module

public import Ohmic.SliceTape

/-! Exact weights on ordered bins. Invalid intermediate states have zero contribution. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

variable {x : Line V M} [NeZero n]

def energy (x : Line V M) (n : ℕ) [NeZero n] (i : Fin n) :=
  price D (stock x.1.start (tape x n) i.val) (tape x n i)

def average (x : Line V M) (n : ℕ) [NeZero n] := (n:ℝ)⁻¹ * ∑ i, energy D x n i

def hops (x : Line V M) : ℝ := ∏ i, D.β * D.t (x.1.edge i) * boson x i / rate M D.β D.t

def phase (x : Line V M) : ℝ := D.θ * winding D.a x

theorem admissible (h : regular x) (ho : ordered x n)
    (he : entryWeight D n x.1.start x.1.start (tape x n) ≠ 0) : legal x := by
  rw [entryWeight,stock_close h ho] at he
  split at he
  · rename_i hc
    have hi (j : Fin x.1.n) :
        localWeight D n (raw x (time x j)) (some (x.1.edge j)) ≠ 0 := by
      have hv := (prod_ne_zero_iff.mp he) (bin n (time x j)) (mem_univ _)
      have hj : tape x n (bin n (time x j)) = some (x.1.edge j) := filled ho.1 j
      rwa [stock_jump ho,hj] at hv
    refine ⟨fun j => ⟨h.1 j,fun hj => hi j ?_⟩,h.2,congrFun hc.symm,fun j => ?_⟩
    · simp [localWeight,amplitude,hj]
    · by_contra hh
      exact hi j (by simp [localWeight,show ¬valid M (raw x (time x j)) from hh])
  contradiction

theorem jump_product (hx : legal x) (ho : ordered x n) :
    ∏ i, amplitude D (stock x.1.start (tape x n) i.val) (tape x n i) =
      (hops D x : ℂ) * Complex.exp (↑(phase D x) * Complex.I) := by
  have e := prod_assign ho.1
    (fun i b => amplitude D (stock x.1.start (tape x n) i.val) b) (fun _ => rfl)
  refine e.trans ?_
  rw [hops,phase,winding,Int.cast_sum,mul_sum,Complex.ofReal_sum,sum_mul,
    Complex.exp_sum,Complex.ofReal_prod,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  change amplitude D (stock x.1.start (tape x n) (bin n (time x j)).val) (some (x.1.edge j)) = _
  rw [stock_jump ho,amplitude,ite_eq_right (hx.1 j).2]
  rfl

theorem eval_complex (h : regular x) (ho : ordered x n) :
    entryWeight D n x.1.start x.1.start (tape x n) =
      if legal x then ((Real.exp (-(D.β * average D x n)) * hops D x:ℝ):ℂ) *
        Complex.exp (↑(phase D x) * Complex.I)
      else 0 := by
  by_cases hx : legal x
  · have hc : unpack x.1.start = stock x.1.start (tape x n) n := by
      rw [stock_close h ho]
      exact funext fun j => (hx.2.2.1 j).symm
    have hv (i : Fin n) : valid M (stock x.1.start (tape x n) i.val) := by
      rw [stock_bin h ho]
      exact raw_bounds hx _
    rw [ite_eq_left hx,entryWeight,ite_eq_left hc]
    simp only [localWeight,hv,ite_true]
    rw [prod_mul_distrib,jump_product D hx ho,← Complex.ofReal_prod,← Real.exp_sum]
    have he : ∑ i : Fin n, -(D.β * energy D x n i / n) = -(D.β * average D x n) := by
      rw [average,sum_neg_distrib,← sum_div,← mul_sum]
      ring
    unfold energy at he
    rw [he,← mul_assoc,← Complex.ofReal_mul]
  · have he := mt (admissible D h ho) hx
    rw [not_not] at he
    simp [he,hx]

theorem eval (h : regular x) (ho : ordered x n) :
    diagWeight D n x.1.start (tape x n) =
      if legal x then Real.exp (-(D.β * average D x n)) * hops D x * Real.cos (phase D x)
      else 0 := by
  rw [diagWeight,eval_complex D h ho]
  split
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rfl

end Ohmic.Slice
