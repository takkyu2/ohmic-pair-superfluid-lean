module

public import Ohmic.VaryCost

/-! Removing the coincident source in finite-volume tests of long-range pair order. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {m : Matter} {n : ℕ} {r : ℝ} {c : Scheme m} {ρ q : ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem open_nonneg (H : E → Finset V) (A : E → V → ℤ)
    (hm : m.Proper) (u : V × Bool → ℤ) : 0 ≤ openMass H A m u :=
  tsum_nonneg fun a => mul_nonneg ((p_weight H A hm).nn a) (bit_nn _)

theorem single_nonneg (H : E → Finset V) (A : E → V → ℤ)
    (hm : m.Proper) (s : Bool) (u : V → ℤ) : 0 ≤ single H A m s u :=
  div_nonneg (open_nonneg H A hm _) (Z_pos H A hm).le

theorem pair_nonneg (H : E → Finset V) (A : E → V → ℤ)
    (hm : m.Proper) (u : V → ℤ) : 0 ≤ pair H A m u :=
  div_nonneg (open_nonneg H A hm _) (Z_pos H A hm).le

def offMean (G : V → V → ℝ) (x : V) :=
  (∑ y, if y=x then 0 else G x y) / Fintype.card V

theorem solid_mean (hc : c.works q) (x : Cube.Vertex n) :
    ((QXY.side n:ℝ)^3-1)/(2*(QXY.side n:ℝ)^3) ≤ offMean (pair3 m) x := by
  have ht := sum_le_sum (s:=univ) (fun y _ =>
    show 1/2 - (if y=x then (1:ℝ)/2 else 0) ≤ (if y=x then 0 else pair3 m x y) by
      by_cases h : y=x
      · simp [h]
      simpa [h] using solid_order hc x y)
  simp only [sum_sub_distrib,sum_const,card_univ,size3,nsmul_eq_mul,sum_ite_eq',
    mem_univ,ite_true,Nat.cast_pow] at ht
  rw [offMean,size3,Nat.cast_pow]
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by positivity))
  exact le_of_eq (by ring)

theorem upper_to_zero (hr : 0 < r) : Tendsto (upperCurve r) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => 1+(d:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun d => by simp) tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hr).comp h

theorem small_ball (n d : ℕ) :
    ∑ x : Site n, (if R x < d then (1:ℝ) else 0) ≤ ∑ k ∈ range d, 8*((k:ℝ)+1) := by
  have h (r : ℕ) : (if r < d then (1:ℝ) else 0) =
      ∑ k ∈ range d, if r = k then (1:ℝ) else 0 := by simp
  rw [sum_congr rfl (fun x _ => h (R x)),sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast shell_bound n k

theorem plane_bound (hc : c.works q) (hb : Budget c ρ r) (x : Site n) (d : ℕ) :
    offMean (pair2 m) x ≤ upperCurve r d +
      (∑ k ∈ range d, 8*((k:ℝ)+1))/(Fintype.card (Site n):ℝ) := by
  have he (y : Site n) : (if y=x then 0 else pair2 m x y) ≤
      upperCurve r d + if R (y-x) < d then 1 else 0 := by
    have hh : 0 < upperCurve r d := by unfold upperCurve; positivity
    by_cases hy : y=x
    · rw [ite_eq_left hy]
      split <;> linarith
    rw [ite_eq_right hy]
    apply le_trans (pair_power hc hb x y)
    have hr := neg_nonpos.mpr hb.positive.le
    split
    · have ht : upperCurve r (R (y-x)) ≤ (1:ℝ)^(-r) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by simp) hr
      rw [Real.one_rpow] at ht
      linarith
    rename_i ht
    rw [add_zero]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_left (le_of_not_gt ht) 1) hr
  have ht := sum_le_sum (s:=univ) (fun y _ => he y)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at ht
  have hv : 0 < (Fintype.card (Site n):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [offMean,div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne',mul_comm (upperCurve r d)]
  exact ht.trans (add_le_add le_rfl ((Equiv.sum_comp (Equiv.subRight x)
    (fun z => if R z < d then (1:ℝ) else 0)).trans_le (small_ball n d)))

theorem size_plane (n : ℕ) : Fintype.card (Site n) = QXY.side n ^ 2 := by
  simp only [Site,Coord,Fintype.card_prod,ZMod.card,sq]

theorem plane_mean (hc : c.works q) (hb : Budget c ρ r) (x : ∀ n, Site n) :
    Tendsto (fun n => offMean (pair2 m) (x n)) atTop (𝓝 0) := by
  have hv : Tendsto (fun n => (Fintype.card (Site n):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro n
    rw [size_plane,Nat.cast_le]
    unfold QXY.side
    nlinarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := half_pos hε
  obtain ⟨d,hd⟩ := ((upper_to_zero hb.positive).eventually (gt_mem_nhds h)).exists
  filter_upwards [(hv.const_div_atTop (∑ k ∈ range d, 8*((k:ℝ)+1))).eventually
    (gt_mem_nhds h)] with n hn
  have hx : 0 ≤ offMean (pair2 m) (x n) := by
    refine div_nonneg (sum_nonneg (fun y _ => ?_)) (Nat.cast_nonneg _)
    split
    · exact le_rfl
    exact pair_nonneg _ _ hc.proper _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]
  exact (plane_bound hc hb (x n) d).trans_lt ((add_lt_add hd hn).trans_eq (add_halves ε))

end Clock.Dyson

end Phase
end Ohmic
