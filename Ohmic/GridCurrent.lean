module

public import Ohmic.Planar
public import Ohmic.Spatial

/-! Divergence and cut currents on the periodic square. Both odd and even sides are included. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


def dip {V : Type} [DecidableEq V] (x y a : V) : ℤ :=
  (if a = x then 1 else 0) - (if a = y then 1 else 0)

def flowCharge {V E : Type} [DecidableEq V] (b : E → V × V) (e : E) :=
  dip (b e).1 (b e).2

def tally {E : Type} [Fintype E] (a j : E → ℤ) := ∑ e, j e * a e

namespace Planar

open QXY.Dipole

variable {n : ℕ} {w : ℤ → ℝ}

def steps (n : ℕ) (e : Bond n) : Site n × Site n := (e.1,tip e)

def crossing (n : ℕ) (i : Bool) (e : Bond n) : ℤ :=
  if e.2 = i ∧ coord i e.1 = column n then 1 else 0

theorem tip_eq (x : Site n) (e : Bond n) : x = tip e ↔ x-step e.2 = e.1 :=
  sub_eq_iff_eq_add.symm

theorem grid_charge (j : Current n) (x : Site n) :
    (net (flowCharge (steps n)) j x : ℝ) = source x (realFlow j) := by
  rw [net,Fintype.sum_prod_type_right]
  have h (i : Bool) : (∑ y : Site n, j (y,i) * flowCharge (steps n) (y,i) x) =
      j (x,i) - j (x-step i,i) := by
    have hv (y : Site n) : j (y,i) * flowCharge (steps n) (y,i) x =
        (if x = y then j (y,i) else 0) - (if x-step i = y then j (y,i) else 0) := by
      unfold flowCharge steps dip
      simp only [tip_eq]
      split_ifs <;> simp_all
    simp only [hv,Finset.sum_sub_distrib,sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fintype.sum_bool,h,h]
  simp only [source,realFlow,Int.cast_add,Int.cast_sub,LinearMap.coe_mk,AddHom.coe_mk]
  ring

theorem grid_winding (j : Current n) (i : Bool) :
    (tally (crossing n i) j:ℝ) = periodSum n i (realFlow j) := by
  cases i <;> simp [tally,crossing,Fintype.sum_prod_type_right,
    coord,mul_ite,periodSum,directed,flux,Dipole.flip,realFlow]

theorem dip_charge (x y : Site n) :
    (dip 0 x y:ℝ) = chargePair x y := by
  simp [dip,chargePair,unitAt,bit]
  split_ifs <;> simp_all

theorem layer_at (u : Site n → ℤ) :
    atCharge (currents w) (net (flowCharge (steps n))) u =
      ∑' j, layer w (fun x => -(u x:ℝ)) j := by
  refine tsum_congr fun j => ?_
  have he : net (flowCharge (steps n)) j + u = 0 ↔
      Charges (fun x => -(u x:ℝ)) (realFlow j) := by
    rw [funext_iff,Charges]
    refine forall_congr' fun x => ?_
    rw [Pi.add_apply,Pi.zero_apply,← grid_charge,← eq_neg_iff_add_eq_zero]
    norm_cast
  simp only [layer,currents,he]

theorem partition_eq (n : ℕ) :
    partition w (flowCharge (steps n)) = ∑' j : Current n, layer w 0 j := by
  rw [partition,layer_at]
  simp
  rfl

theorem source_eq (x : Site n) :
    corr w (flowCharge (steps n)) (dip 0 x) =
      ((∑' j, layer w (changed x 0 (-1)) j) + ∑' j, layer w (changed x 0 1) j)/2 := by
  rw [corr,layer_at,layer_at]
  unfold changed
  simp only [Pi.neg_apply,Int.cast_neg,neg_neg,dip_charge,Pi.zero_apply,zero_add,neg_mul,one_mul]

theorem plane_lower (hw : Good w) (x : Site n) (hx : x ≠ 0) :
    (reward 192 / 4 * (1+(R x:ℝ))^(-(384*softness):ℝ)) * partition w (flowCharge (steps n)) ≤
      corr w (flowCharge (steps n)) (dip 0 x) := by
  have h := free_source hw 0 hx
  rw [reward_path] at h
  rw [partition_eq,source_eq]
  linarith only [h]

def wound {V E : Type} [Fintype E] (w : ℤ → ℝ) (A : E → V → ℤ) (a : E → ℤ) :=
  ∑' j, currents w j * bit (net A j = 0) * bit (tally a j ≠ 0)

theorem seam_lower (hw : Good w) (n : ℕ) (i : Bool) :
    reward 8/6 * partition w (flowCharge (steps n)) ≤
      wound w (flowCharge (steps n)) (crossing n i) := by
  rw [partition_eq]
  refine (free_loop (n:=n) hw 0 i 0).trans_eq (tsum_congr fun j => ?_)
  have he : (net (flowCharge (steps n)) j = 0) ↔ Charges 0 (realFlow j) := by
    rw [funext_iff,Charges]
    simp only [← grid_charge,Pi.zero_apply,Int.cast_eq_zero]
  simp only [layer,currents,he,← grid_winding,add_zero,ne_eq,Int.cast_eq_zero]

end Planar

end Phase
end Ohmic
