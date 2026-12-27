module

public import Ohmic.Scalars
public import Ohmic.Allowance

/-! A common interface for the scalar estimates of one-edge measures. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {V E Ω : Type} [Fintype E] [DecidableEq V] {b n : ℕ}

structure Wires (H : E → Finset V) (A : E → V → ℤ) : Prop where
  link : Linked H A
  unit : UnitEnds H A
  ends : ∀ e, (H e).card = 2
  inj : Function.Injective H
  flat : NoTriangle H
  degree : ∀ i, (Thin.incident H i).card ≤ 6

def strong (b : ℕ) := 4 * strength b

/-- Edge register, forgetful map, base weight, one-end amplitude and bin set. -/
structure Device (Ω : Type) (b n : ℕ) where
  read : Ω → Stream (bins b) n
  p : Ω → ℝ
  g : Ω → ℝ
  binsAt : Ω → Finset (Fin (bins b))
  η : ℝ
  θ : ℝ

namespace Device

variable (d : Device Ω b n)

def cap (y : Ω) :=
  if paired (d.read y) then absorb (d.θ * strong b ^ 2) (d.read y) else d.g y

def base (H : E → Finset V) (v : V) := center (Thin.incident H v) d.g

def lower (H : E → Finset V) (v : V) := gate (Thin.incident H v) d.g d.binsAt d.η

def short (H : E → Finset V) (v : V) :=
  shortfall (Thin.incident H v) d.cap d.g d.binsAt d.η

end Device

variable [Fintype Ω] {J T w r : ℝ} {K : ℕ}
    {d : Device Ω b n} {H : E → Finset V} {A : E → V → ℤ} {t : Time (bins b) n → ℝ}

/-- Scalar data sufficient to control all mixtures of the two site labels. -/
structure Calibrated (d : Device Ω b n) (J T w r : ℝ) (t : Time (bins b) n → ℝ) (K : ℕ) : Prop where
  warm : Warm b n J T w t
  cutoff : w ≤ 1/2
  rate : 0 < r
  small : r ≤ 1
  nn : ∀ z, 0 ≤ d.p z
  raw : ∀ y, ∑ z, d.p z * bit (d.read z = y) = weight (strength b) J y
  gn : ∀ z, 0 ≤ d.g z
  ratio : ∀ z, d.g z ≤ absorb (d.θ * strong b ^ 2) (d.read z)
  lo : 3/4 ≤ d.θ
  hi : d.θ ≤ (1-K/(bins b:ℝ)) / (1+w)
  retained : 0 ≤ d.η
  below : d.η ≤ 1
  spill_le : spill T b K ≤ tiny (envelope T) r
  tight : ∃ L U D q : ℝ, L ≤ normalizer d.p d.g ∧ normalizer d.p d.cap ≤ U ∧
    spreadOut d.p d.g d.binsAt q ∧ (bins b:ℝ)*36*q^2 ≤ D ∧
    fits (envelope T) (tiny (envelope T) r) L U d.η D

namespace Calibrated

variable (h : Calibrated d J T w r t K)
include h

theorem charged : 1 ≤ normalizer d.p d.g := by
  obtain ⟨_,_,_,_,h₁,_,_,_,h₂⟩ := h.tight
  exact h₂.1.trans h₁

theorem g_le (z : Ω) : d.g z ≤ d.cap z := by
  unfold Device.cap
  split
  · exact h.ratio z
  exact le_rfl

theorem cap_le (z : Ω) : d.cap z ≤ modest b (d.read z) := by
  have h₁ : 12 * strength b ^ 2 ≤ d.θ * strong b ^ 2 := by
    unfold strong
    nlinarith only [mul_le_mul_of_nonneg_right h.lo (sq_nonneg (strength b))]
  have h₂ := absorb_anti h₁ (d.read z)
  unfold Device.cap
  split
  · exact h₂
  exact (h.ratio z).trans h₂

theorem root : ∑ z, d.p z * Real.sqrt (d.cap z) ≤ envelope T := by
  let f (y : Stream (bins b) n) := Real.sqrt (modest b y)
  have hh := root_bound h.warm h.cutoff (f:=modest b) (fun _ => le_rfl)
  rw [← sum_push h.raw f] at hh
  exact le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (h.cap_le z)) (h.nn z)) hh

theorem estimate [Nonempty Ω] [DecidableEq E] (hw : Wires H A) (v : V) :
    funds d.p (Thin.incident H v) (d.short H v) ≤ tiny (envelope T) r := by
  obtain ⟨L,U,D,q,hL,hU,hq,hD,hl,hd,a,ha,hfit⟩ := h.tight
  exact (deficit h.nn h.gn h.g_le h.retained h.below hq (hw.degree v)
    (Real.one_le_exp (by positivity)) hl hL hU (by simpa using hD) hd h.root ha).trans
      (hfit _ (hw.degree v))

theorem base_le (hw : Wires H A) (v : V) (x : E → Ω) :
    d.base H v x ≤ bath A w (strength b) t v (d.read ∘ x) :=
  dominated h.warm h.cutoff hw.link hw.unit v (hw.degree v) h.gn
    (fun y => (h.g_le y).trans (h.cap_le y)) x

theorem ordinary [DecidableEq E] (hw : Wires H A) {v : V} {x : E → Ω}
    (hx : ¬rare H A d.read K (ball H v) x) :
    bath A w (strong b) t v (d.read ∘ x) ≤ center (Thin.incident H v) d.cap x := by
  let _ : NeZero b := ⟨h.warm.scale.pos.ne'⟩
  have hy := typical_of_lift hw.link hw.ends hw.inj hx
  refine (hy.upper hw.link hw.unit h.warm.low h.warm.high h.warm.time h.hi).trans_eq ?_
  exact prod_congr rfl fun e he => (ite_eq_left (hy.clean e he)).symm

end Calibrated

end Clock

end Phase
end Ohmic
