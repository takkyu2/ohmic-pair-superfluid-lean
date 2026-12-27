module

public import Ohmic.CapWindow

/-! Uniform phase estimates as the cap grows with U times the cap squared bounded. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Micro

open Classical

open QXY QXY.Ray QXY.Dipole

variable {m : Matter} {c : Scheme m} {p : Matter} {β U ρ r : ℝ} {n : ℕ}

theorem enlarged (hs : (c.transport (p.atBeta β)).works rarity)
    (hb : Budget (c.transport (p.atBeta β)) ρ r)
    (hbp : 0 < β) (hn : p.d.ν ≤ n) (hU : 0 < U)
    (h₁ : U*n^2 ≤ p.d.U*p.d.ν^2) (h₂ : U ≤ 2*p.alpha*p.w) :
    phase (((p.atCap n).withU U).atBeta β) (reward 192/4) (384*softness) r floorTwist
      (roof c ρ r) := by
  have hle : (β*U)*n^2 ≤ (p.atBeta β).d.U*(p.atBeta β).d.ν^2 := by
    change (β*U)*n^2 ≤ β*p.d.U*p.d.ν^2
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hbp.le
  have ht := hs.enlarge hn (mul_pos hbp hU) hle
  have hc : Budget ((c.transport (p.atBeta β)).transport
      (((p.atBeta β).atCap n).withU (β*U))) ρ r :=
    ⟨hb.allow,hb.positive,hb.small,hb.cost_le⟩
  let y := ((p.atBeta β).atCap n).withU (β*U)
  have he : ((p.atCap n).withU U).atBeta β = y := rfl
  have hr : roof c ρ r = roof ((c.transport (p.atBeta β)).transport y) ρ r := rfl
  have hy : y.d.U < 4*y.alpha*y.w := scaled_cost (p.atCap n) hU h₂ hbp
  have hz := order_at ht hc hy
  rw [he,hr]
  exact phase_of hz

theorem base_cap (hn : p.d.ν ≤ n) (hU : 0 < U) (hν : 0 < p.d.ν)
    (h : U*n^2 ≤ p.d.U*p.d.ν^2) : U ≤ p.d.U := by
  have he : (p.d.ν:ℝ)^2 ≤ (n:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left he hU.le).trans h) (by positivity)

end Ohmic.Phase.Clock.Dyson.Micro
