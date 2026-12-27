module

public import Ohmic.ChargedPath

/-! Exact label decomposition and projection of events forcing a prescribed total character. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {X Y V E Ω : Type} [AddCommGroup X] [Fintype X] [Fintype Y]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]

theorem project_bound {w : Y → ℝ} {χ : Y → Ch X} {g : X → ℝ}
    (he : Expansion g w χ) (hp : ∀ x, 0 ≤ g x) (hn : ∀ y, 0 ≤ w y)
    (ψ : Ch X) (F : Y → Prop) (hf : ∀ y, F y → χ y * ψ = 1) :
    ∑ y, w y * bit (F y) ≤ mean g := by
  have hh := Phase.avg_sum (fun y => (w y:ℂ)) (fun y => χ y * ψ)
    (hasSum_fintype _).summable
  simp only [mul_apply,← mul_assoc,tsum_mul_right,fun x => (he x).tsum_eq] at hh
  have hg := congrArg Complex.re hh
  simp only [avg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,tsum_fintype,Complex.re_sum,mul_zero] at hg
  refine le_trans (b:=∑ y, w y * bit (χ y * ψ = 1))
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bit_mono (hf y)) (hn y)) ?_
  rw [← hg]
  exact mean_mono fun x => mul_le_of_le_one_right (hp x) (le_trans (le_abs_self _) (cs_abs ψ x))

variable {b n K : ℕ} {ε J T w r a c : ℝ} {d : Device Ω b n} {φ : E → Ω → Ch X}
    {k : E → X → ℝ} {H : E → Finset V} {A : E → V → ℤ} {Q : V → (E → Ω) → ℝ}
    {rev : Ω ≃ Ω} {t : Time (bins b) n → ℝ}

def siteLaw (d : Device Ω b n) (H : E → Finset V) (Q : V → (E → Ω) → ℝ)
    (ε : ℝ) (U : Finset V) :=
  stateWeight d.p (label (d.lower H) Q ε U)

def projectedLaw (d : Device Ω b n) (φ : E → Ω → Ch X) (H : E → Finset V)
    (Q : V → (E → Ω) → ℝ) (ε : ℝ) (U : Finset V) :=
  mean (layer d.p φ (d.lower H) Q ε U)

theorem siteLaw_sum (d : Device Ω b n) (H : E → Finset V) (Q : V → (E → Ω) → ℝ)
    (he : 0 < ε) (F : (E → Ω) → ℝ) :
    ∑ x, stateWeight d.p Q x * F x =
      ∑ U, coin ε U * ∑ x, siteLaw d H Q ε U x * F x := by
  simp only [mul_sum]
  rw [sum_comm (s:=univ (α:=Finset V))]
  refine sum_congr rfl fun x _ => ?_
  simp only [siteLaw,stateWeight,← mul_assoc,mul_comm (coin _ _) (∏ i, d.p (x i)),← sum_mul]
  simp only [mul_assoc,← mul_sum,label_product (d.lower H) Q he]

theorem projectedLaw_sum (d : Device Ω b n) (φ : E → Ω → Ch X)
    (H : E → Finset V) (Q : V → (E → Ω) → ℝ) (he : 0 < ε) :
    ∑ U, projectedLaw d φ H Q ε U = mean (value d.p φ Q) := by
  rw [layers_sum d.p φ (d.lower H) Q he]
  exact (map_sum (averaging X) (layer d.p φ (d.lower H) Q ε) univ).symm

end Clock.Dyson

end Phase
end Ohmic
