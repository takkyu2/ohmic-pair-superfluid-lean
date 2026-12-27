module

public import Ohmic.Mesh

/-! Even harmonic series and their joint laws. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

open Fock Finset

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

variable [Fintype X] {w u : ℤ → ℝ}

def Mirror (w : ℤ → ℝ) := ∀ j, w (-j) = w j

def bond (w : ℤ → ℝ) (χ : Ch X) (x : X) := ∑' n : ℤ, w n * cs (χ^n) x

theorem cs_abs (χ : Ch X) (x : X) : |cs χ x| ≤ 1 := by
  simpa only [cs,AddChar.norm_apply] using Complex.abs_re_le_norm (χ x)

theorem bond_expansion (h : Weight w) (he : Mirror w) (χ : Ch X) :
    Expansion (bond w χ) w (fun j => χ^j) := by
  intro x
  let f := fun j : ℤ => (w j:ℂ)*(χ^j) x
  have hs : Summable f := char_total h (fun j => χ^j) x
  have hc : (starRingEnd ℂ) (∑' j, f j) = ∑' j, f j := by
    rw [Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq f]
    apply tsum_congr
    intro j
    simp only [f,map_mul,Complex.conj_ofReal,Equiv.neg_apply,he j,zpow_neg,AddChar.inv_apply,
      AddChar.map_neg_eq_conj]
  have hr : (∑' j, f j).re = bond w χ x := by
    rw [Complex.re_tsum hs]
    simp [f,bond,Complex.mul_re,cs]
  have hh : (∑' j, f j) = (bond w χ x : ℂ) := by
    have hm := congrArg Complex.im hc
    rw [Complex.conj_im] at hm
    apply Complex.ext
    · exact hr
    · rw [Complex.ofReal_im]
      linarith
  exact hh ▸ hs.hasSum

theorem bond_safe (h : Weight w) (he : Mirror w) (χ : Ch X) : Safe (bond w χ) :=
  (bond_expansion h he χ).safe h

theorem bond_cos {t : ℝ} (ht : 0 < t) (χ : Ch X) (x : X) :
    bond (Bessel.I t) χ x = Real.exp (2*t*cs χ x) :=
  ((Bessel.expansion ht χ).re x).tsum_eq

theorem bond_le (h : Weight w) (he : Mirror w) (χ : Ch X) (x : X) :
    |bond w χ x| ≤ ∑' j, w j := by
  have hs := (bond_expansion h he χ).re x
  rw [← hs.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hs.summable.norm.tsum_le_tsum (fun j => ?_) h.sum)
  rw [norm_mul,Real.norm_of_nonneg (h.nn _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (h.nn _) (cs_abs _ _)

omit [Fintype X] in
theorem bond_scale (χ : Ch X) (x : X) (a : ℝ) :
    bond (fun j => w j/a) χ x = bond w χ x / a := by
  unfold bond
  rw [← tsum_div_const]
  exact tsum_congr fun j => by ring

theorem bond_blend {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (a : ℝ) (χ : Ch X) (x : X) :
    bond (Bessel.blend t r a) χ x = bond (Bessel.core t r) χ x + a * Bessel.I t 0 := by
  have he : Mirror (Bessel.core t r) := fun j => by simp [Bessel.core,Bessel.B,Bessel.even]
  refine HasSum.tsum_eq ?_
  refine (((bond_expansion (Bessel.core_weight ht hr) he χ).re x).add
    (hasSum_ite_eq (0:ℤ) (a*Bessel.I t 0))).congr_fun fun i => ?_
  by_cases hi : i = 0 <;> simp [Bessel.blend,hi,cs]

end Phase
end Ohmic
