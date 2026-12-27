module

public import Ohmic.Uniform

/-! Integer charge geometry, row counts and basis vectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

theorem polarization (r u v : V → ℝ) :
    2 * link r u v = link r u u + link r v v - link u v v := by
  simp only [link,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem charge_gap {u v : V → ℝ} (h : u ≠ v) : 0 < link u v v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨j,Finset.mem_univ _,mul_self_pos.mpr (sub_ne_zero.mpr hj)⟩

theorem integral_compatible (hr : T.Regular K) (hi : ∀ i j, ∃ n : ℤ, T.r i j = n) :
    T.Compatible 2 := by
  intro i j k hj hk h
  have hj' := hr.edge i j hj
  have hk' := hr.edge i k hk
  have h1 := polarization (T.r i) (T.r j) (T.r k)
  have h2 := charge_gap h
  have h3 : -(2:ℝ)*link (T.r i) (T.r j) (T.r k) ≤
      link (T.r i) (T.r j) (T.r j) + link (T.r i) (T.r k) (T.r k) := by
    simp only [link,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    nlinarith [sq_nonneg ((T.r i l - T.r j l) + (T.r i l - T.r k l))]
  refine ⟨by linarith, ?_⟩
  have h4 : link (T.r i) (T.r j) (T.r k) < 2 := by linarith
  choose f hf using hi
  let n := ∑ l, (f i l - f j l)*(f i l - f k l)
  have hn : link (T.r i) (T.r j) (T.r k) = n := by simp [n,link,hf]
  rw [hn] at h4 ⊢
  have hl : n < 2 := by exact_mod_cast h4
  exact_mod_cast (show n ≤ 1 by omega)

theorem count_split (hr : T.Regular K) (he : ∀ i, ∑ j, T.B i j = K) (j : C) :
    T.count j + T.other j = K^2 := by
  rw [count,other,← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (∑ k, T.B i k) * T.B j i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib,Finset.sum_mul,hr.sym j i]
      exact Finset.sum_congr rfl fun k _ => by unfold neutral off; ring
    _ = K^2 := by simp only [he,← Finset.mul_sum,sq]

theorem count_isolated (hr : T.Regular K) (he : ∀ i, ∑ j, T.B i j = K)
    (hb : ∀ j k, T.B j k = 0 ∨ T.B j k = 1) (j : C)
    (hj : ∀ k, T.r j = T.r k → j = k) : T.count j = K := by
  rw [count, ← he j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [neutral,block,ite_eq_left rfl,hr.sym i j]
    rcases hb j i with h|h <;> rw [h] <;> ring
  · intro k _ h
    have he' : T.r j ≠ T.r k := fun he => h (hj k he).symm
    simp [neutral,block,he']
  · simp

def point {X : Type} (i j : X) : ℝ := if i = j then 1 else 0

omit [Fintype C] in
theorem point_ne {i j : C} (h : i ≠ j) : point i ≠ point j := by
  intro he
  simpa [point,h.symm] using congrFun he i

theorem point_link {i j : V} (h : i ≠ j) : link (point i) (point j) (point j) = 2 := by
  have e : ∀ k, (point i k - point j k) * (point i k - point j k) =
      point i k + point j k := by
    intro k
    unfold point
    split_ifs <;> first | ring1 | grind
  simp only [link,e,Finset.sum_add_distrib]
  norm_num [point]

omit [Fintype V] in
theorem point_unit (i : C) : scalarNorm (point i) = 1 := by simp [point,scalarNorm,ite_pow]

theorem point_hop (T : Net V C) (i : C) :
    T.scalarHop (point i) = ∑ j, T.B j i * T.B j i := by
  unfold scalarHop
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [point,neutral,block]
    · intro l _ h; simp [point, Ne.symm h]
    · simp
  · intro l _ h; simp [point, Ne.symm h]
  · simp

theorem point_upper (hr : T.Regular K) {u : ℝ} (hu : 0 ≤ u)
    (he : ∀ i, ∑ j, T.B i j = K) (hb : ∀ i j, T.B i j = 0 ∨ T.B i j = 1)
    (i : C) : T.effectiveEdge u ≤ u*T.D i - K := by
  have hs := effective_le hr hu (point i)
  have hw : (∑ j, T.B j i * T.B j i) = K := by
    rw [← he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr.sym j i]
    rcases hb i j with h|h <;> simp [h]
  rw [point_unit, mul_one,effective,point_hop,hw] at hs
  simpa [point,scalarCost,ite_pow,mul_ite] using hs

theorem eff_row [Nonempty C] (h : T.Regular K) {u e : ℝ} (he : ∀ i, e ≤ u*T.D i - T.count i) :
    e ≤ T.effectiveEdge u := by
  refine le_csInf ?_ ?_
  · exact ⟨_,fun _ => 1,by simp [scalarNorm,Fintype.card_pos],rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [le_div_iff₀ ha,effective]
    refine le_trans ?_ (sub_le_sub le_rfl (scalar_rows h a))
    simp only [scalarNorm,scalarCost,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_right (he i) (sq_nonneg (a i))]

end Net

end Fock
end Ohmic
