module

public import Ohmic.SliceAppend
public import Ohmic.SliceAllocate

/-! From the matrix power to fixed-length continuous-time integrals. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

theorem unroll (f : Tape V (k+1) → ℂ) :
    ∑ y, f y = ∑ y : Tape V k, ∑ b : Arc V, f (append y b) := by
  rw [← (Fin.snocEquiv (n:=k) (fun _ => Arc V)).sum_comp f,Fintype.sum_prod_type,sum_comm]
  rfl

theorem power (n k : ℕ) (m z : State V M) :
    (step D n ^ k) m z = ∑ y : Tape V k, (↑(scale D n ^ (slots y).card):ℂ) *
      entryWeight D n m z y := by
  induction k generalizing z with
  | zero =>
    have he : unpack z = unpack m ↔ m = z := by
      exact ⟨fun h => by simpa using congrArg (pack M) h.symm,by rintro rfl; rfl⟩
    simp [Matrix.one_apply,entryWeight,stock,he,slots]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply,unroll]
    simp only [ih,sum_mul]
    simp only [step,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← concat,slots_append,pow_add,Complex.ofReal_mul,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    cases b <;> simp only [ite_true,reduceCtorEq,ite_false,pow_zero,pow_one,Complex.ofReal_one]
      <;> ring

open Phase.Clock.Dyson (cubeTime)

def diagWeight (n : ℕ) (m : State V M) (y : Tape V n) :=
  (entryWeight D n m m y).re

def sampledTerm (n : ℕ) [NeZero n] (m : State V M) (k : ℕ) :=
  rate M D.β D.t ^ k / k.factorial *
    ∑ l : Fin k → V × V, ∫ s, sampling (diagWeight D n m) l s ∂cubeTime k

theorem expansion (n : ℕ) [NeZero n] (m : State V M) :
    HasSum (sampledTerm D n m) ((step D n ^ n) m m).re := by
  rw [power,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,scale]
  exact allocation (rate M D.β D.t) (diagWeight D n m)

end Ohmic.Slice
