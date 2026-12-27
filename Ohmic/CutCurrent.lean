module

public import Ohmic.Selection

/-! The factor of two from a common physical twist is retained before averaging. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {E V : Type} [Fintype E] [Fintype V] {w : ℤ → ℝ}

def cutAction (w : ℤ → ℝ) (A : E → V → ℤ) (a : E → ℤ) (k : ℕ) (θ : Extended V k) :=
  ∏ e, bond w (withCut k (A e) (2*a e)) θ

theorem cut_phase (A : E → V → ℤ) (a j : E → ℤ) (k : ℕ) :
    (∏ e, withCut k (A e) (2*a e) ^ j e) = withCut k (net A j) (2*tally a j) := by
  apply AddChar.ext
  rintro ⟨θ,c⟩
  have h : 2*tally a j = ∑ i, 2*a i*j i := by
    rw [tally,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [withCut_at,← total_phase,h]
  simp only [_root_.prod_apply,AddChar.zpow_apply,withCut_at,mul_zpow,prod_mul_distrib,← zpow_mul]
  congr 1
  simp only [← AddChar.map_zsmul_eq_zpow,Finset.sum_smul,root_sum]

theorem cut_expansion (hw : Weight w) (he : Mirror w) (A : E → V → ℤ) (a : E → ℤ) (k : ℕ) :
    Expansion (cutAction w A a k) (currents w)
      (fun j => withCut k (net A j) (2*tally a j)) := by
  unfold cutAction currents
  simpa only [cut_phase] using product_expansion (D := fun _ : E => ℤ)
    (fun i => bond_expansion hw he (withCut k (A i) (2*a i)))

theorem cut_mass (hw : Weight w) (he : Mirror w) (A : E → V → ℤ) (a : E → ℤ) :
    Tendsto (fun k => mean (fun θ => cutAction w A a k (θ,0)))
      atTop (𝓝 (partition w A)) := by
  simpa only [partition,atCharge,add_zero,closedMass] using
    choose_zero (current_weight hw) (cut_expansion hw he A a)

theorem cut_paid (hw : Weight w) (he : Mirror w) (A : E → V → ℤ) (a : E → ℤ) :
    Tendsto (fun k => mean (fun θ => cutAction w A a k (θ,0)) - mean (cutAction w A a k))
      atTop (𝓝 (Planar.wound w A a)) := by
  simpa [Planar.wound,nonzeroMass] using
    choose_nonzero (current_weight hw) (cut_expansion hw he A a)

end Phase
end Ohmic
