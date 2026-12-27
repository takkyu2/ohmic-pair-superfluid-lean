module

public import Ohmic.MirrorPairScan
public import Ohmic.MirrorInfluence

/-! The finite mesh diagonal as an integral on the original product of path spaces. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)
variable {x y : Line V M}
variable [Fintype V] (D E : Data V M)

def integrand (β : ℝ) (m : Duo V M) (a b : Tape V n) :=
  mass s ρ u β (record m a b) *
    (entryWeight D n m.1 m.1 a * entryWeight E n m.2 m.2 b).re

theorem slice_eq (β : ℝ) (n : ℕ) (m : Duo V M) :
    slice s ρ u D E β n m = ∑ a : Tape V n, scale D n ^ (slots a).card *
      ∑ b, scale E n ^ (slots b).card * integrand s ρ u D E β m a b := by
  have he := congrArg Complex.re
    (expand D E n m m (fun w : Word (Color V M) n => (mass s ρ u β w : ℂ)))
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    at he
  refine he.trans ?_
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [integrand,both,paid,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

variable [MeasurableSpace V] [MeasurableSingletonClass V]

def law (D : Data V M) := paths V M (rate M D.β D.t)

instance law_finite : IsFiniteMeasure (law D) := by unfold law; infer_instance

def sampledPair (β : ℝ) (n : ℕ) [NeZero n] (m : Duo V M) :=
  pairScan m (integrand s ρ u D E β (n:=n) m)

theorem slice_integral (β : ℝ) (n : ℕ) [NeZero n] (m : Duo V M) :
    slice s ρ u D E β n m =
      ∫ p, sampledPair s ρ u D E β n m p ∂(law D).prod (law E) := by
  rw [slice_eq]
  exact (pair_integral _ _ (rate_pos ..).le (rate_pos ..).le m _).symm

end Ohmic.Mirror
