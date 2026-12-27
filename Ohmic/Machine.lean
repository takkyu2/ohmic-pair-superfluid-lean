module

public import Ohmic.DualRead
public import Ohmic.Floor

/-! Uniform single-clock estimates, also for a slightly larger hopping rate. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor Bessel

variable {b n : ℕ} {p : Recipe} {J T w r η θ : ℝ}
    {S : Finset (Fin (bins b))}

namespace Recipe

structure Ready (p : Recipe) (b n : ℕ) (J T w r η θ : ℝ) : Prop where
  valid : p.Valid b n
  warm : Warm b n (4*J) T w (instant (bins b) n)
  wsmall : w ≤ 1/2
  jle : p.J ≤ J
  rate : 0 < r
  small : r ≤ 1
  lo : 3/4 ≤ θ
  hi : θ ≤ (1-p.K/(bins b:ℝ)) / (1+w)
  rel : θ ≤ p.a
  retained : 0 ≤ η
  below : η ≤ 1
  spill_le : spill T b p.K ≤ tiny (envelope T) r
  tight : ∃ L U D : ℝ, L ≤ p.L * p.total ∧ Real.exp (4*J^2/θ) + envelope T / 2^p.N ≤ U ∧
    (bins b:ℝ)*36*(p.K / (bins b:ℝ))^2 ≤ D ∧
    fits (envelope T) (tiny (envelope T) r) L U η D
  positive : 1 ≤ 2*(p.L * (Real.exp (-(2*p.t)) - (Real.exp (2*p.t) - p.total)))

variable (h : p.Ready b n J T w r η θ)

namespace Valid

variable (hv : p.Valid b n)
include hv

theorem pay_reveal (S : Finset (Fin (bins b))) (z : Hidden b n) :
    p.amplitude b z.2.2 ≤ pay b (p.cost (flux true z.2.2)) p.v (p.reveal S z) := by
  rcases (hv.amplitude_nn z.2.2).eq_or_lt with he|he
  · exact he.ge.trans (pay_nn _ _ hv.discount.le _)
  refine (hv.le_pay _).trans_eq ?_
  rw [pay,pay,p.reveal_visits,absorb,absorb,p.reveal_energy S (support he)]

theorem cap_reveal (S : Finset (Fin (bins b))) (ha : θ ≤ p.a) (z : Hidden b n) :
    p.amplitude b z.2.2 ≤ absorb (θ * strong b ^ 2) (p.reveal S z) := by
  refine (hv.pay_reveal S z).trans (pay_cap _ hv.discount.le hv.one ?_ _)
  unfold cost chargePrice
  split
  · exact ha
  exact ha.trans hv.ordered

theorem mass_mono (hj : p.J ≤ J) (S : Finset (Fin (bins b))) (η θ : ℝ) :
    p.L * p.total ≤ normalizer (p.machine S n J η θ).p (p.machine S n J η θ).g := by
  rw [p.machine_mass,← hv.mass]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (bare_mono b hv.jump.le hj _) (sq_nonneg _)

end Valid

namespace Ready

include h

theorem raise (hj : p.J ≤ J) : p.Ready b n p.J T w r η θ := by
  refine { h with
    jle := le_rfl
    warm := { h.warm with
      j := by have := h.valid.jump; positivity
      room := by linarith [h.warm.room] }
    tight := ?_ }
  obtain ⟨L,U,D,h₁,h₂,h₃,h₄⟩ := h.tight
  refine ⟨L,U,D,h₁,le_trans ?_ h₂,h₃,h₄⟩
  gcongr
  · linarith [h.lo]
  exact h.valid.jump.le

theorem payment {X : Type} [AddCommGroup X] [Fintype X] (χ : Ch X) (x : X)
    (S : Finset (Fin (bins b))) :
    1 ≤ 2 * (p.response χ x *
      normalizer (p.machine S n p.J η θ).p (p.machine S n p.J η θ).g) := by
  rw [p.machine_mass,h.valid.mass,response]
  have h₀ := h.valid.total_pos
  rw [show p.total⁻¹ * bond (core p.t p.r) χ x * (p.L * p.total) =
      p.L * bond (core p.t p.r) χ x by field_simp]
  exact h.positive.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (core_floor h.valid.temp h.valid.chain χ x) h.valid.prefactor.le)
    (by norm_num))

theorem calibrate (hS : S.card = p.K) :
    Calibrated (p.machine S n J η θ) (4*J) T w r (instant (bins b) n) p.K := by
  have hp := liftRaw_nn (b:=b) (n:=n) (h.valid.jump.le.trans h.jle)
  refine ⟨h.warm,h.wsmall,h.rate,h.small,hp,p.raw_eq J S,
    fun z => h.valid.amplitude_nn _,h.valid.cap_reveal S h.rel,h.lo,h.hi,h.retained,h.below,
    h.spill_le,?_⟩
  obtain ⟨L,U,D,h₁,h₂,h₃,h₄⟩ := h.tight
  refine ⟨L,U,D,p.K / (bins b:ℝ),h₁.trans (h.valid.mass_mono h.jle S _ _),?_,
    p.machine_spread S hS _ _ _ _,h₃,h₄⟩
  refine le_trans (upper_cap (d:=p.machine S n J η θ) (N:=p.N) h.warm h.wsmall hp
    (fun z => h.valid.amplitude_nn z.2.2) (p.raw_eq J S) ?_ ?_ (by
      change 0 < θ; linarith [h.lo])) h₂
  · intro z
    exact (h.valid.cap_reveal S h.rel z).trans (absorb_anti
      (by unfold strong; nlinarith only [mul_le_mul_of_nonneg_right h.lo (sq_nonneg (strength b))]) _)
  intro z hg hy
  change p.N ≤ visits (p.reveal S z)
  rw [p.reveal_visits]
  exact (support hg).count (fun he => hy (p.reveal_paired S he))

end Ready
end Recipe

end Clock

end Phase
end Ohmic
