module

public import Ohmic.PointLimit

/-! The normalized microscopic loss dominates the same loss on any chosen set of paired bonds. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V L I : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [Fintype I]
    {m : Matter} {c : Scheme m} {q : ℝ}
    {H : E → Finset V} {A : E → V → ℤ} {k : ℕ}

def testLoss (I : Type) [Fintype I] (k : ℕ) (hk : 0 < k) : Probe (Extended I k) where
  z := Phase.fixed 0
  n := (increment k)⁻¹ • (Phase.fixed 0 - Phase.fixed 1)
  pos := fun h => mean_pos fun x => h (x,0)
  mono := fun h => mean_mono fun x => h (x,0)
  grows := by
    intro p r hp hr
    have he := (Probe.defect ((odd_mesh k).pi I) (odd_mesh k) 1).grows hp hr
    let t := (Fintype.card (I → Mesh k):ℝ)⁻¹
    have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (inv_nonneg.mpr (increment_pos hk).le)
      (sq_nonneg t))
    simp only [Probe.defect,Probe.testAt,LinearMap.sub_apply,LinearMap.coe_mk,AddHom.coe_mk,
      sliceSum,t] at hh
    simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.sub_apply,Phase.fixed,
      LinearMap.coe_mk,AddHom.coe_mk,mean]
    convert hh using 1 <;> ring

theorem loss_apply (hk : 0 < k) (p : Extended I k → ℝ) :
    (testLoss I k hk).n p = loss p := by
  change (increment k)⁻¹ * (point p 0 - point p 1) = _
  rw [loss,div_eq_inv_mul]

theorem compare_loss (hc : c.works q) (hw : Wires H A) (a : E → ℤ)
    {ι : L → E} (hι : Function.Injective ι)
    (hk : 0 < k) (ht : ∀ᶠ n in atTop, c.Fine k n) :
    let p := twisted H A m a k
    let d := cutAction c.s.w (fun e => duo (A (ι e))) (fun e => a (ι e)) k
    point p 0 * loss d ≤ point d 0 * loss p := by
  have h := compare_kept hc hw ht (threaded A a k true) (threaded A a k false)
    (cut_exponent k) (testLoss _ k hk) hι
  simp only [threaded_pair,loss_apply] at h
  exact h

end Clock.Dyson

end Phase
end Ohmic
