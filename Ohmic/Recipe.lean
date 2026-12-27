module

public import Ohmic.Supply

/-! Thin the affordable edge histories to the exact wrapped Bessel law. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Bessel

/-- A single list of numerical parameters, with no graph data. -/
structure Recipe where
  K : ℕ
  N : ℕ
  k : ℕ
  J : ℝ
  a : ℝ
  f : ℝ
  v : ℝ
  t : ℝ
  r : ℝ
  L : ℝ

namespace Recipe

variable {b n : ℕ} (p : Recipe)

def target (j : ℤ) := p.L * wrapped p.t p.r p.k j
def fund (b n : ℕ) (j : ℤ) := pool b n p.K p.N p.J p.a p.f p.v j
def cost (j : ℤ) := chargePrice p.a p.f p.N j
def cheap {B : ℕ} (x : Stream B n) := lowWord p.K p.N x
def accepts (x : Tape b n) := screen p.K p.N (flux true x) x

def ratio (b n : ℕ) (j : ℤ) := Real.sqrt (p.target j / p.fund b n j)

def amplitude (b : ℕ) (x : Tape b n) :=
  if p.accepts x then p.ratio b n (flux true x) * pay b (p.cost (flux true x)) p.v x else 0

structure Valid (b n : ℕ) : Prop where
  temp : 0 < p.t
  chain : 0 < p.r
  prefactor : 0 < p.L
  jump : 0 < p.J
  discount : 0 < p.v
  one : p.v ≤ 1
  ordered : p.a ≤ p.f
  paid : paidOff b n p.K p.N p.k p.J p.a p.f p.v p.t p.r p.L

variable {p} (h : p.Valid b n)

namespace Valid

include h

theorem target_nn (j) : 0 ≤ p.target j :=
  mul_nonneg h.prefactor.le ((wrapped_weight h.temp h.chain _).nn _)

theorem fund_nn (j) : 0 ≤ p.fund b n j := pool_nn b n p.K p.N h.jump _ _ _ j

theorem ratio_le (j) : p.ratio b n j ≤ 1 := by
  have hm := h.fund_nn j
  have hp : p.target j ≤ p.fund b n j := h.paid j
  apply Real.sqrt_le_iff.mpr
  rw [one_pow]
  refine ⟨zero_le_one,?_⟩
  rcases hm.eq_or_lt with hm|hm
  · simp [← hm]
  exact (div_le_one hm).mpr hp

theorem ratio_sq (j) : p.fund b n j * p.ratio b n j ^ 2 = p.target j := by
  have hm := h.fund_nn j
  have hp : p.target j ≤ p.fund b n j := h.paid j
  have ht := h.target_nn j
  rw [ratio,Real.sq_sqrt (div_nonneg ht hm)]
  rcases hm.eq_or_lt with hm|hm
  · rw [← hm,zero_mul]
    exact le_antisymm ht (hp.trans hm.ge)
  exact mul_div_cancel₀ _ hm.ne'

theorem amplitude_nn (x : Tape b n) : 0 ≤ p.amplitude b x := by
  unfold amplitude
  split
  · exact mul_nonneg (Real.sqrt_nonneg _) (pay_nn _ _ h.discount.le _)
  exact le_rfl

theorem le_pay (x : Tape b n) : p.amplitude b x ≤ pay b (p.cost (flux true x)) p.v x := by
  unfold amplitude
  split
  · exact mul_le_of_le_one_left (pay_nn _ _ h.discount.le _) (h.ratio_le _)
  exact pay_nn _ _ h.discount.le _

theorem le_absorb {θ : ℝ} (ha : θ ≤ p.a) (x : Tape b n) :
    p.amplitude b x ≤ absorb (θ * strong b ^ 2) x := by
  refine (h.le_pay x).trans (pay_cap _ h.discount.le h.one ?_ x)
  unfold cost chargePrice
  split
  · exact ha
  exact ha.trans h.ordered

theorem recovered (j : ℤ) :
    ∑ x : Tape b n, bare b p.J x * p.amplitude b x ^ 2 * bit (flux true x = j) =
      p.target j := by
  rw [← h.ratio_sq j]
  conv_rhs => unfold fund pool; rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : flux true x = j
  · simp only [amplitude,accepts,he,mass,cost]
    by_cases ha : screen p.K p.N j x
    · rw [ite_eq_left ha,bit_true ha,bit_true trivial]
      ring
    simp [ha,bit]
  have ha : ¬screen p.K p.N j x := fun hs => he hs.flux
  rw [bit_false he,bit_false ha,mul_zero,mul_zero,zero_mul]

theorem pushforward :
    Push (fun x : Tape b n => bare b p.J x * p.amplitude b x ^ 2)
      (flux true) p.target := by
  intro j
  rw [← h.recovered j]
  exact hasSum_fintype _

end Valid

theorem support {p : Recipe} {x : Tape b n} (hx : 0 < p.amplitude b x) : p.accepts x := by
  by_contra hn
  simp [amplitude,hn] at hx

end Recipe

end Clock

end Phase
end Ohmic
