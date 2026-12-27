module

public import Mathlib
public import Ohmic.Scalars
public import Ohmic.BoseWinding
public import Ohmic.OrderLaws

/-! The physical Bose trace, summability and free-energy curvature before any volume limit. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def law (m : Matter) : Prop :=
  0 < mass H A m 0 ∧ ∀ q, support q →
    Summable (term H A m q) ∧ (∀ l, 0 ≤ term H A m q l) ∧
    ∀ l : Events E, D A l + q = 0 →
      Integrable (fun u => ∏ v, siteTrace H A m v l.2 u) (cubeTime l.1)

def twist (m : Matter) (n : ℕ) (a : E → ℤ) : Prop :=
  ∀ s : Bool,
    (∀ t : ℝ, HasSum (peierlsTerm H A m s a t) (realZ H A m s a t : ℂ)) ∧
    realZ H A m s a 0 = mass H A m 0 ∧ (∀ᶠ t in 𝓝 0, 0 < realZ H A m s a t) ∧
    Summable (fun l => term H A m 0 l * (W s a (j l))^2) ∧
    HasDerivAt (energy H A m s a) 0 0 ∧
    HasDerivAt (deriv (energy H A m s a)) (variance H A m s a) 0 ∧
    modulus H A m n s a =
      (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * deriv (deriv (energy H A m s a)) 0

def flow (m : Matter) (n d : ℕ) (a : E → ℤ) (b C : ℝ) : Prop :=
  twist H A m n a ∧
  modulus H A m n true a ∈ Set.Icc b C ∧
  modulus H A m n false a ∈ Set.Icc 0 (C*Real.sqrt (rateBox d n)) ∧
  modulus H A m n false a ≤ C ∧ prob H A m false a ∈ Set.Icc 0 (rateBox d n)

theorem well_defined (hw : Wires H A) (hm : m.Proper) : law H A m := by
  refine ⟨partition_pos H A hw hm,fun q hq => ?_⟩
  have h := sector_weight H A hw hm hq
  exact ⟨h.sum,h.nn,integrable H A hw hm hq⟩

theorem curvature (hw : Wires H A) (hm : m.Proper) (n : ℕ) (a : E → ℤ) :
    twist H A m n a := by
  intro s
  have h₂ := moments_sum H A hw hm (W_test s a).sq
  have h := log_curvature (X:=fun l => W s a (j l)) (sector_weight H A hw hm zero_source)
    (partition_pos H A hw hm) (moments_sum H A hw hm (W_test s a)) h₂
  refine ⟨peierls_sum H A hw hm s a,zero_cosine ..,h.1,h₂,h.2.1,h.2.2,?_⟩
  exact congrArg (fun r : ℝ => (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * r) h.2.2.deriv.symm

theorem flow_of (hw : Wires H A) (hm : m.Proper) {n d : ℕ} {a : E → ℤ} {b C : ℝ}
    (hl : flowLaw H A m n d a b C) : flow H A m n d a b C := by
  refine ⟨curvature H A hw hm n a,?_⟩
  simp only [modulus_eq H A hw hm,prob,mean_eq H A hw hm]
  exact hl.2

end Micro

end Clock.Dyson

end Phase
end Ohmic
