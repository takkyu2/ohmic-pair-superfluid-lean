module

public import Ohmic.Observables

/-! Equality of the clock limit and the continuous-time hopping series for all exponential observables. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {k n B : ℕ} [NeZero n] [NeZero B] (H : E → Finset V) (A : E → V → ℤ)
    {m : Matter} {f : Current E → ℝ}

theorem discrete_current (F : (E → Stream B n) → ℝ) (l : Listing E k) (f : Current E → ℝ) :
    discrete (fun y => F y * f (flows y)) l = discrete F l * f (current l) := by
  rw [discrete,discrete,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases h : distinct (layout B n k E (l,tags B n u))
  · simp only [sample,current_eq h,mul_assoc]
  simp only [sample,bit_false h,zero_mul]

theorem finite_series (m : Matter) (n : ℕ) [NeZero n] (f : Current E → ℝ) :
    HasSum (fun k => ∑ l : Listing E k, pAt H A m n ⟨k,l⟩ * f (current l))
      (finiteSum H A m n f) := by
  have he := allocation (n:=n) (B:=bins m.b) (jump m.b n m.J)
    (fun y => factors H A m y * f (flows y))
  simpa only [pAt,finiteSum,Matter.weight,stateWeight,bare_eq,intensityAt,discrete_current,
    factors,mul_assoc] using! he

theorem finite_eq (hm : m.Proper) (hf : observable f) (n : ℕ) [NeZero n] :
    finiteSum H A m n f = ∑' a, pAt H A m n a * f (j a) := by
  rw [← (finite_series H A m n f).tsum_eq,
    (observable.sumAt (n:=n) H A hm hf).tsum_sigma]
  simp only [j,tsum_fintype]

theorem clock_limit (hm : m.Proper) (hf : observable f) :
    Tendsto (fun n => finiteSum H A m (n+1) f) atTop (𝓝 (thermal H A m f)) := by
  simp only [finite_eq H A hm hf]
  exact observable.limit H A hm hf

end Clock.Dyson

end Phase
end Ohmic
