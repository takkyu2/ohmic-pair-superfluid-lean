module

public import Ohmic.Continuum

/-! The zero-jump sector has positive mass. The closed thermal normalization never vanishes. -/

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
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def emptyEvents (E : Type) : Events E := ⟨0,Fin.elim0⟩

omit [Fintype E] in
theorem idle_current (l : Listing E 0) : current l = 0 := by
  ext
  simp [current]

omit [Fintype V] in
theorem idle_bosons (d : Well) (hd : d.Proper) (v : V) (l : Listing E 0) (u : Fin 0 → ℝ) :
    0 < bosons H A d v l u := by
  rw [bosons]
  split
  · rw [traceSite]
    refine div_pos (sum_pos (fun r hr => ?_) ⟨(0,0),by simp [Well.space]⟩)
      (pow_pos (Well.denom_pos hd.warm) _)
    have he (s : Bool) (S) : occupation d u (rise A l v) r s S =
        (d.ν:ℤ) - baseHole r s := by
      have hr' (T : Finset (Fin 0)) : T = ∅ := Subsingleton.elim _ _
      simp [occupation,highest,rise,hr']
    have h : legal d u (occupation d u (rise A l v) r) := by
      intro s i
      rw [he]
      have := Well.base_bound hr s
      omega
    rw [contribution,ite_eq_left h]
    simp [elements,ends,closure,he,potential,Real.exp_pos]
  exact zero_lt_one

theorem idle_factor (hm : m.Proper) (l : Listing E 0) (u : Fin 0 → ℝ) :
    0 < fixed H A m l u :=
  prod_pos fun _ _ => mul_pos (idle_bosons H A m.d hm.well _ _ _) (Real.exp_pos _)

theorem idle_mass (hm : m.Proper) :
    0 < p H A m (emptyEvents E) := by
  let u : Fin 0 → ℝ := Fin.elim0
  let l : Listing E 0 := Fin.elim0
  have he : fixed H A m l = (fun _ => fixed H A m l u) :=
    funext fun x => congrArg _ (Subsingleton.elim x u)
  change 0 < intensity m ^ 0 / ↑(Nat.factorial 0) * timeMass H A m l
  rw [timeMass,he,integral_const]
  simpa using idle_factor H A hm l u

def balance (z : Current E) (i : V × Bool) := divergence A z i.1 i.2

def D (a : Events E) := balance A (j a)

def Z (m : Matter) := closedMass (p H A m) (D A)

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem balance_zero : balance A 0 = 0 := by
  ext
  simp [balance,divergence,net]

theorem Z_pos (hm : m.Proper) : 0 < Z H A m := by
  have h := p_weight H A hm
  refine lt_of_lt_of_le ?_ ((h.mask (fun a => D A a = 0)).sum.le_tsum
    (emptyEvents E) (fun a _ => mul_nonneg (h.nn a) (bit_nn _)))
  have hd : D A (emptyEvents E) = 0 := by
    rw [D,j,emptyEvents]
    exact (congrArg _ (idle_current _)).trans (balance_zero A)
  rw [bit_true hd,mul_one]
  exact idle_mass H A hm

end Clock.Dyson

end Phase
end Ohmic
