module

public import Ohmic.Exponential

/-! A Dirichlet energy bound on the exponential moment restricted to one exact source sector. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V X : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X] {m : Matter} {c : Scheme m} {q ρ : ℝ}
    {k n : ℕ} {H : E → Finset V} {A : E → V → ℤ}

def cost (T ρ : ℝ) := slopeCost (edgeRadius T ρ) (64 * envelope T)

def paid (A : E → V → ℤ) (s : Bool) (u : E → ℝ) (v : V × Bool → ℤ) (z : Current E) :=
  Real.exp (work s u z) * bit (balance A z + v = 0)

omit [Fintype X] in
theorem generator_expansion (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (n : ℕ)
    (ξ ζ : E → Ch X) (x : X) (s : Bool) (u : E → ℝ) :
    generator H A m n ξ ζ x s (fun i => (u i:ℂ)) =
    ∑ y : m.History E n, ((m.weight H A y * Real.exp (work s u (flows y)) : ℝ):ℂ) *
      phase ξ ζ (flows y) x := by
  apply sum_congr rfl
  intro y _
  simp only [work,pairing,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_intCast]
  ring

theorem finite_tilt (hc : c.works q) (ht : c.Fine k n) (hw : Wires H A)
    (hr : Reserve m.J c.u ρ) (s : Bool) {u : E → ℝ} (hu : ∀ e, |u e| < edgeRadius c.T ρ)
    (v : V × Bool → ℤ) :
    finiteSum H A m n (paid A s u v) ≤
      Real.exp (cost c.T ρ * squareCost u) *
        mean (m.angle H A n (species A k true) (species A k false)) := by
  let ξ := species A k true
  let ζ := species A k false
  let P := fun x => generator H A m n ξ ζ x s
  have hb (x) := (generator_disk hc ht hw hr ξ ζ (plain_exponent k) x s).bound hu
  have he (x) : ‖P x (fun i => (u i:ℂ))‖ ≤
      Real.exp (cost c.T ρ * squareCost u) * m.angle H A n ξ ζ x := by
    rw [← zero_norm ht hw ξ ζ (plain_exponent k) x s]
    exact hb x
  rw [← meanL]
  refine le_trans ?_ (mean_mono he)
  simp only [finiteSum,paid,← mul_assoc]
  refine project_complex (fun x => generator_expansion H A m n ξ ζ x s u)
    (fun y => mul_nonneg (m.nonnegative H A hc.proper _) (Real.exp_pos _).le)
    (harmonic k v) (fun y => balance A (flows y) + v = 0) ?_
  intro y hy
  unfold ξ ζ
  rw [phase_pair,harmonic_mul,hy]
  exact AddChar.ext _ _ fun x => by simp [harmonic_apply,AddChar.map_zero_eq_one,one_apply]

theorem exponential_bound (hc : c.works q) (hw : Wires H A)
    (hr : Reserve m.J c.u ρ) (s : Bool) {u : E → ℝ} (hu : ∀ e, |u e| < edgeRadius c.T ρ)
    (v : V × Bool → ℤ) :
    thermal H A m (paid A s u v) ≤ Real.exp (cost c.T ρ * squareCost u) * Z H A m := by
  have hp := p_weight H A hc.proper
  have hn := plain_expansion H A hc.proper
  refine ge_of_tendsto ((choose_closed hp hn).const_mul _) ?_
  filter_upwards [hc.2.2] with k hk
  have ht := angle_converges H A hc.proper (species A k true) (species A k false)
  have ho : observable (paid A s u v) :=
    (work_test s u).mul (observable.mask (fun z => balance A z + v = 0))
  refine le_of_tendsto_of_tendsto (clock_limit H A hc.proper ho)
    ((linear_tendsto ht (averaging _)).const_mul _) ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hk] with n hh
  exact finite_tilt hc hh hw hr s hu v

end Clock.Dyson

end Phase
end Ohmic
