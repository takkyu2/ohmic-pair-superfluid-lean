module

public import Ohmic.Products

/-! Current representation on a finite set with oriented bonds and arbitrary integer charges. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {V E : Type} [Fintype V] [Fintype E] {w : ℤ → ℝ}

def currents (w : ℤ → ℝ) (j : E → ℤ) := ∏ e, w (j e)

def net (A : E → V → ℤ) (j : E → ℤ) (x : V) := ∑ e, j e * A e x

def action (w : ℤ → ℝ) (A : E → V → ℤ) (k : ℕ) (θ : V → Mesh k) :=
  ∏ e, bond w (harmonic k (A e)) θ

theorem current_weight (h : Weight w) : Weight (currents (E:=E) w) :=
  weight_product (D := fun _ : E => ℤ) (w:=fun _ => w) (fun _ => h)

omit [Fintype E] in
theorem root_sum (k : ℕ) (q : E → Mesh k) (s : Finset E) :
    root k (∑ e ∈ s, q e) = ∏ e ∈ s, root k (q e) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

theorem total_phase (A : E → V → ℤ) (j : E → ℤ) (k : ℕ) :
    (∏ e, harmonic k (A e) ^ j e) = harmonic k (net A j) := by
  apply AddChar.ext
  intro θ
  simp only [_root_.prod_apply,AddChar.zpow_apply,harmonic_apply,net,sum_smul,mul_smul]
  rw [sum_comm,root_sum]
  simp only [← Finset.smul_sum,AddChar.map_zsmul_eq_zpow]

theorem action_expansion (h : Weight w) (he : Mirror w) (A : E → V → ℤ) (k : ℕ) :
    Expansion (action w A k) (currents w) (fun j => harmonic k (net A j)) := by
  unfold action currents
  simpa only [total_phase] using product_expansion (D := fun _ : E => ℤ)
    (fun i => bond_expansion h he (harmonic k (A i)))

variable [DecidableEq V]

def corr (w : ℤ → ℝ) (A : E → V → ℤ) (u : V → ℤ) :=
  (atCharge (currents w) (net A) u + atCharge (currents w) (net A) (-u))/2

def partition (w : ℤ → ℝ) (A : E → V → ℤ) := atCharge (currents w) (net A) 0

theorem spatial_pair (h : Weight w) (he : Mirror w) (A : E → V → ℤ) (u : V → ℤ) :
    Tendsto (fun k => mean (fun θ => action w A k θ * cs (harmonic k u) θ))
      atTop (𝓝 (corr w A u)) :=
  mesh_pair (current_weight h) (action_expansion h he A) u

theorem spatial_sum (h : Weight w) (he : Mirror w) (A : E → V → ℤ) :
    Tendsto (fun k => mean (action w A k)) atTop (𝓝 (partition w A)) := by
  have h₁ := spatial_pair h he A 0
  simpa [corr,cs,partition,AddChar.map_zero_eq_one,← two_mul] using h₁

omit [Fintype V] [DecidableEq V] in
theorem partition_pos (h : Weight w) (h0 : 0 < w 0) (A : E → V → ℤ) :
    0 < partition w A := by
  refine lt_of_lt_of_le ?_ (((current_weight (E:=E) h).mask (fun j => net A j + 0 = 0)).sum.le_tsum
    0 (fun j _ => mul_nonneg (current_weight h |>.nn j) (bit_nn _)))
  have he : net A 0 = 0 := by ext; simp [net]
  rw [bit_true (by rw [he,zero_add]),mul_one]
  exact prod_pos fun _ _ => h0

end Phase
end Ohmic
