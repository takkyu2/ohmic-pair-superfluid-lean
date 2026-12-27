module

public import Ohmic.BoseLower

/-! A joint bound on the physical bath, uniform even on overlapping high currents. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {b n : ℕ} {E V : Type} [Fintype E] [DecidableEq V] {S : Finset (Fin (bins b))}
    {H : E → Finset V} {A : E → V → ℤ} {p : Recipe} {w : ℝ}

/-- The two prices before dividing by the bath approximation factor. -/
structure Tariff (p : Recipe) (w : ℝ) where
  regular : ℝ
  high : ℝ
  first : 0 < regular
  second : 0 < high
  budget : regular⁻¹ + 6 * high⁻¹ ≤ 1
  low_eq : p.a = regular / (1-w)
  high_eq : p.f = high / (1-w)

namespace Tariff

variable (u : Tariff p w)

def low (p : Recipe) (z : Hidden b n) := (flux true z.2.2).natAbs ≤ p.N

def bill (z : Hidden b n) := price u.regular u.high (low p z)

theorem bill_pos (z : Hidden b n) : 0 < u.bill z := price_pos u.first u.second _

theorem equal (z : Hidden b n) :
    p.cost (flux true z.2.2) * strong b ^ 2 = strong b ^ 2 / (1-w) * u.bill z := by
  by_cases hl : (flux true z.2.2).natAbs ≤ p.N <;>
    simp [Recipe.cost,chargePrice,bill,price,low,u.low_eq,u.high_eq,hl] <;> ring

theorem cheap_of_low {z : Hidden b n} (hz : p.accepts z.2.2) (hl : low p z) :
    p.cheap z.2.2 := by
  unfold low at hl
  rw [Recipe.accepts,screen,ite_eq_left hl] at hz
  exact hz.1

theorem signal_hit (hs : S.card = p.K) (j : Time (bins b) n) {z : Hidden b n}
    (hz : p.accepts z.2.2) (hl : low p z) (hj : signal (p.reveal S z) j ≠ 0) :
    j.1 ∈ rotating S z.2.1 := by
  have hh := cheap_of_low hz hl
  exact p.reveal_mem S hs hh (Classical.byContradiction fun hn => hj (used_signal (p.reveal_paired S hh) hn))

variable [NeZero b] {i : V} {x : E → Hidden b n}
include u

omit [NeZero b] in
theorem headroom (hs : S.card = p.K) (j : Time (bins b) n)
    (hw : Wires H A) (ha : ∀ e ∈ Thin.incident H i, p.accepts (x e).2.2)
    (hc : clear (Thin.incident H i) (fun z : Hidden b n => rotating S z.2.1) x) :
    ∑ e ∈ Thin.incident H i,
      (if signal (p.reveal S (x e)) j = 0 then 0 else (u.bill (x e))⁻¹) ≤ 1 := by
  have hu := cost_budget (Thin.incident H i) (fun e => (signal (p.reveal S (x e)) j:ℝ))
    (fun e => low p (x e)) (hw.degree i) u.first u.second u.budget
  simp only [Int.cast_eq_zero] at hu
  refine hu ?_
  intro e he f hf h₁ h₂ h₃ h₄
  by_contra hne
  exact disjoint_left.mp (hc he hf hne) (signal_hit hs j (ha e he) h₁ (by exact_mod_cast h₃))
    (signal_hit hs j (ha f hf) h₂ (by exact_mod_cast h₄))

theorem absorbed {w' C : ℝ} (cover : C^2/(1-w') ≤ strong b^2/(1-w))
    (hs : S.card = p.K) (hw : Wires H A) (h₁ : 0 < w') (h₂ : w' < 1)
    (ha : ∀ e ∈ Thin.incident H i, p.accepts (x e).2.2)
    (hc : clear (Thin.incident H i) (fun z : Hidden b n => rotating S z.2.1) x) :
    (∏ e ∈ Thin.incident H i, absorb (p.cost (flux true (x e).2.2) * strong b ^ 2)
      (p.reveal S (x e))) ≤ bath A w' C (instant (bins b) n) i (p.reveal S ∘ x) := by
  refine le_trans ?_ (bath_budget hw.link hw.unit h₁ h₂
    (instant_time (NeZero.pos _) n) _ (fun e => u.bill (x e)) (fun e => u.bill_pos _)
    (fun j => u.headroom hs j hw ha hc))
  refine prod_le_prod₀ (fun _ _ => (absorb_pos ..).le) fun e _ => ?_
  rw [u.equal]
  exact absorb_anti (mul_le_mul_of_nonneg_right cover (u.bill_pos _).le) _

end Tariff

end Clock

end Phase
end Ohmic
