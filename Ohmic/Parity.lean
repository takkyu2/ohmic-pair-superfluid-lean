module

public import Ohmic.IdleGas

/-! Joint time and current reversal, also for the unsymmetrized two-point sector. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter} {n : ℕ}

def play (m : Matter) (E : Type) (n : ℕ) : Equiv.Perm (m.History E n) where
  toFun x := back ∘ x
  invFun x := back ∘ x
  left_inv _ := funext fun _ => back_twice _
  right_inv _ := funext fun _ => back_twice _

omit [DecidableEq E] in
theorem play_weight (x : m.History E n) : m.weight H A (play m E n x) = m.weight H A x := by
  change m.weight H A (back ∘ x) = _
  simp only [Matter.weight,stateWeight,Well.physical_rev,Function.comp_apply,bare_eq,reverse_visits]

omit [Fintype E] [DecidableEq E] in
theorem play_flows (x : m.History E n) : flows (play m E n x) = -flows x := by
  ext e s
  exact reverse_flux _ _

theorem play_sum (m : Matter) (n : ℕ) (f : Current E → ℝ) :
    finiteSum H A m n (fun z => f (-z)) = finiteSum H A m n f := by
  rw [finiteSum,finiteSum,← Equiv.sum_comp (play m E n) (fun x => m.weight H A x * f (flows x))]
  simp only [play_weight,play_flows]

theorem thermal_neg (hm : m.Proper) (f : Current E → ℝ) (h : ∀ z, |f z| ≤ 1) :
    thermal H A m (fun z => f (-z)) = thermal H A m f := by
  have he := clock_limit H A hm (observable.bounded (f:=fun z => f (-z)) zero_le_one (fun z => h _))
  simp only [play_sum] at he
  exact tendsto_nhds_unique he (clock_limit H A hm (observable.bounded zero_le_one h))

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem balance_neg (z : Current E) : balance A (-z) = -balance A z := by
  ext
  simp [balance,divergence,net]

theorem sector_neg (hm : m.Proper) (u : V × Bool → ℤ) :
    atCharge (p H A m) (D A) (-u) = atCharge (p H A m) (D A) u := by
  have hh := thermal_neg H A hm (fun z => bit (balance A z + u = 0))
    (fun _ => (abs_of_nonneg (bit_nn _)).trans_le (bit_le _))
  refine Eq.trans ?_ hh
  simp only [atCharge,D,thermal,balance_neg]
  exact tsum_congr fun a => by
    have h (v : V × Bool → ℤ) : v + -u = 0 ↔ -v + u = 0 := by
      rw [← neg_eq_zero,neg_add,neg_neg]
    simp [h]

theorem symmetric_source (hm : m.Proper) (u : V × Bool → ℤ) :
    sourceMass (p H A m) (D A) u = atCharge (p H A m) (D A) u := by
  rw [sourceMass,sector_neg H A hm]
  ring

end Clock.Dyson

end Phase
end Ohmic
