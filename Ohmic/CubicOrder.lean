module

public import Ohmic.Dyadic
public import Ohmic.Readout

/-! Long range order for the cubic comparison currents, with all constants independent of size. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


theorem dip_argument {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (p q : V) (θ : V → Mesh k) :
    harmonic k (dip p q) θ = root k (θ p - θ q) := by
  rw [harmonic_apply]
  simp [dip,sub_smul,ite_smul,sum_sub_distrib]

theorem bond_dip {V : Type} [Fintype V] [DecidableEq V] (w : ℤ → ℝ) (k : ℕ)
    (p q : V) (θ : V → Mesh k) :
    bond w (harmonic k (dip p q)) θ = bond w (root k) (θ p-θ q) := by
  simp only [bond,cs,AddChar.zpow_apply,dip_argument]

namespace Cube

variable {n : ℕ} {X : Type} [AddCommGroup X] [Fintype X] (s : Scale) (χ : Ch X)

theorem chord (x y : X) :
    (Slice.spin χ 1 x - Slice.spin χ 1 y)^2 +
    (Slice.spin χ Complex.I x - Slice.spin χ Complex.I y)^2 = 2 - 2*cs χ (x-y) := by
  have hu (z : X) : (χ z).re*(χ z).re + (χ z).im*(χ z).im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,AddChar.norm_apply,one_pow]
  simp [Slice.spin,cs,sub_eq_add_neg x y,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,Complex.mul_re]
  linarith [hu x,hu y]

theorem uniform (p q : Vertex n) :
    mean (density s χ (n:=n)) * (1/2) ≤
    mean (fun θ => density s χ θ * cs χ (θ p-θ q)) := by
  let d := density s χ (n:=n)
  have h₁ := component s χ 1 (by simp) p q
  have h₂ := component s χ Complex.I Complex.norm_I p q
  unfold Control at h₁ h₂
  have hh := add_le_add h₁ h₂
  rw [← sum_add_distrib] at hh
  have he (θ : Vertex n → X) :
      d θ * (Slice.spin χ 1 (θ p) - Slice.spin χ 1 (θ q))^2 +
      d θ * (Slice.spin χ Complex.I (θ p) - Slice.spin χ Complex.I (θ q))^2 =
      2*d θ - 2*(d θ * cs χ (θ p - θ q)) := by
    rw [← mul_add,chord]
    ring
  simp only [show density s χ (n:=n) = d from rfl] at hh
  simp only [he,sum_sub_distrib,← mul_sum] at hh
  have hp : 0 ≤ ∑ θ, d θ := sum_nonneg fun _ _ => (positive s χ _).le
  rw [mean,mean,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (∑ θ, d θ) * (1/2) ≤ ∑ θ, d θ * cs χ (θ p-θ q)
  change _ ≤ (∑ θ, d θ) * (500*slack) + (∑ θ, d θ) * (500*slack) at hh
  linarith only [hh,hp,mul_le_mul_of_nonneg_left slack_tiny hp]

theorem action_eq (k : ℕ) (θ : Vertex n → Mesh k) :
    action s.w (flowCharge (steps n)) k θ = density s (root k) θ := by
  simp only [action,flowCharge,steps,bond_dip,Fintype.prod_prod_type,density,link]

theorem lower (p q : Vertex n) :
    partition s.w (flowCharge (steps n)) * (1/2) ≤ corr s.w (flowCharge (steps n)) (dip p q) := by
  refine le_of_tendsto_of_tendsto
    ((spatial_sum s.wt s.sym (flowCharge (steps n))).mul_const _)
    (spatial_pair s.wt s.sym (flowCharge (steps n)) (dip p q)) (.of_forall fun k => ?_)
  simpa only [mean,action_eq,cs,dip_argument] using uniform s (root k) p q

end Cube

end Phase
end Ohmic
