module

public import Ohmic.HardMean

/-! Two-sided energy estimates by averaging local sectors. The lower estimate uses hopping r t. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {P I : Type} [Fintype P] [Nonempty P] {c : P → V → I} {r p t u δ : ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty (Basis V n)]

theorem upper_cover (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ 4)
    (hc : Covers J c r) (hr : 1 ≤ r) (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u)
    (h : ∀ a, PerParticle (keep (c a) J) n p t u δ) :
    (model J n).bottom p t (u*A p t) - A p t*(model J n).effectiveEdge u ≤
      A p t*(δ+8*(r-1))*pop n := by
  let m : ℝ := pop n
  let e := (model J n).bottom p t (u*A p t) / A p t
  have hA := A_pos hp ht
  have hr' : 0 < r := by linarith
  have he (a : P) : e ≤ (model (keep (c a) J) n).effectiveEdge u + δ*m := by
    apply (div_le_iff₀ hA).mpr
    have hh := micro_delete (n:=n) hg (c a) p ht.le (mul_nonneg hu hA.le)
    unfold m
    linarith only [hh,(abs_le.mp (h a)).2]
  have hx : e - (δ + 8*(r-1))*m ≤ (model J n).effectiveEdge u := by
    apply edge_ge
    intro f
    have ha (a : P) : (model (keep (c a) J) n).scalarHop f ≤
        u*(model J n).scalarCost f - (e-δ*m)*scalarNorm f := by
      have hf := effective_le (graph_reg (keep_graph hg (c a)) n) hu f
      rw [effective,cost_keep] at hf
      linarith only [hf,mul_le_mul_of_nonneg_right (he a) (scalarNorm_nn f)]
    have hy := (hc.second hg f).upper hr'.le ha
    have hb : (model J n).scalarHop f ≤ 8*m*scalarNorm f := hop_particles hg hz f
    apply le_of_mul_le_mul_left _ hr'
    rw [effective]
    linarith only [hy,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr),
      mul_nonneg (sq_nonneg (r-1)) (mul_nonneg (pop_nn n)
        (scalarNorm_nn f))]
  have hb := (div_le_iff₀ hA).mp
    (show e ≤ (model J n).effectiveEdge u + (δ + 8*(r-1))*m from sub_le_iff_le_add.mp hx)
  unfold m at hb
  linarith only [hb]

theorem rescaled (p t r : ℝ) : A p (r*t) = r^2 * A p t := by
  rw [A,A,mul_pow,mul_div_assoc]

theorem lower_cover (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ 4)
    (hc : Covers J c r) (hr : 1 ≤ r) (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u)
    (h : ∀ a, PerParticle (keep (c a) J) n p (r*t) u δ) :
    -(A p t*(r^2*δ+(r^2-1)*(8+u))*pop n) ≤
      (model J n).bottom p t (u*A p t) - A p t*(model J n).effectiveEdge u := by
  let m : ℝ := pop n
  let e := (model J n).effectiveEdge u
  let b := A p (r*t) * (e-δ*m)
  have hr' : 0 < r := by linarith
  have ht' := mul_pos hr' ht
  have ha := (A_pos hp ht').le
  have he (a : P) : b ≤ (model (keep (c a) J) n).bottom p (r*t) (u*A p (r*t)) := by
    have hq : e ≤ (model (keep (c a) J) n).effectiveEdge u := scalar_delete hg _ hu
    unfold b m
    linarith only [mul_le_mul_of_nonneg_left hq ha,(abs_le.mp (h a)).1]
  rw [le_sub_iff_add_le]
  refine le_csInf ((model J n).quotients_inhabited ..) ?_
  rintro _ ⟨v,hv,rfl⟩
  rw [le_div_iff₀ hv]
  have hx (a : P) : r*((model (keep (c a) J) n).kinetic v v) * t ≤
      (model J n).fieldEnergy v + u*A p (r*t)*(model J n).penalty v - b*size v := by
    have hy := (model (keep (c a) J) n).bottom_le
      ((graph_reg (keep_graph hg (c a)) n).bounded p ht'.le (mul_nonneg hu ha)) hv
    rw [energy,field_keep,penalty_keep] at hy
    linarith only [hy,mul_le_mul_of_nonneg_right (he a) hv.le]
  have hy := (((hc.kin v).rescale).mul t).upper zero_le_one hx
  rw [one_mul] at hy
  have hq : -8*m ≤ e := edge_particles hg hz hu
  have hb : (model J n).penalty v ≤ m * size v := penalty_particles J v
  have hh : 0 ≤ (r^2-1)*A p t := mul_nonneg (by nlinarith) (A_nn hp t)
  unfold b at hy
  rw [rescaled] at hy
  change (-(A p t*(r^2*δ+(r^2-1)*(8+u))*m)+A p t*e)*size v ≤ _
  rw [energy]
  linarith only [hy,mul_le_mul_of_nonneg_left hq (mul_nonneg hh hv.le),
    mul_le_mul_of_nonneg_left hb (mul_nonneg hu hh)]

end Ohmic.Fock.Hard
