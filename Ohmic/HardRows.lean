module

public import Ohmic.HardCore

/-! Row and charge bounds for all four local occupations and all fillings. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

omit [Fintype V] in
theorem graph_nn (hg : Graph J) (i j : V) : 0 ≤ J i j := by
  rcases hg.bin i j with h|h <;> simp [h]

theorem factor_nn (hg : Graph J) (x : Basis V n) (s : Bool) (i j : V) :
    0 ≤ factor J x s i j := by unfold factor; split <;> simp [graph_nn hg]

theorem mult (J : V → V → ℝ) (x : Basis V n) (s : Bool) (i j : V) :
    factor J x s i j = J i j * N x s i * (1 - N x s j) := by
  unfold factor live N
  cases x.val s i <;> cases x.val s j <;> simp

theorem row (J : V → V → ℝ) (x : Basis V n) (f : Basis V n → ℝ) :
    (∑ y, hopping J x y * f y) =
      ∑ s, ∑ i, ∑ j, factor J x s i j * f (change x s i j) := by
  simp only [hopping,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp [single,point,mul_ite,ite_mul]

theorem rows (hg : Graph J) {z : ℝ} (hz : ∀ i, ∑ j, J i j ≤ z) (x : Basis V n) :
    (∑ y, hopping J x y) ≤ ((n true:ℝ) + n false)*z := by
  have h (s : Bool) : ∑ i, ∑ j, factor J x s i j ≤ (n s:ℝ)*z := by
    rw [← count x s,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (mul_le_mul_of_nonneg_left (hz i) (N_mem x s i).1)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mult,mul_comm (N x s i)]
    exact mul_le_of_le_one_right (mul_nonneg (graph_nn hg i j) (N_mem x s i).1)
      (sub_le_self _ (N_mem x s j).1)
  have e := row J x (fun _ => 1)
  simp only [mul_one,Fintype.sum_bool] at e
  rw [e,add_mul]
  exact add_le_add (h true) (h false)

def start (s : Bool) (i j : V) := if s then i else j
def stop (s : Bool) (i j : V) := if s then j else i

theorem delta {x : Basis V n} {s : Bool} {i j : V} (h : live x s i j) (l : V) :
    spin x l - spin (change x s i j) l =
      point (start s i j) l - point (stop s i j) l := by
  have hij := h.ne
  obtain ⟨hi,hj⟩ := h
  by_cases he : l = i
  · subst l
    cases s <;> simp [spin,N,change,hi,hj,start,stop,point,Ne.symm hij]
  by_cases hf : l = j
  · subst l
    cases s <;> simp [spin,N,change,hi,hj,start,stop,point,hij]; ring
  have ht := Equiv.swap_apply_of_ne_of_ne he hf
  cases s <;> simp [spin,N,change,ht,start,stop,point,Ne.symm he,Ne.symm hf]

theorem linked {x y : Basis V n} (h : hopping J x y ≠ 0) : link (spin x) (spin y) (spin y) = 2 := by
  obtain ⟨s,-,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨j,-,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  by_cases hv : live x s i j
  · have he : change x s i j = y := by
      by_contra hn; simp [single,point,hn] at hj
    subst y
    have hh : start s i j ≠ stop s i j := by
      cases s <;> simp [start,stop,hv.ne,hv.ne.symm]
    simpa only [link,delta hv] using point_link hh
  simp [single,factor,hv] at hj

theorem regular (hg : Graph J) {K z : ℝ} (hz : ∀ i, ∑ j, J i j ≤ z)
    (hk : ((n true:ℝ) + n false)*z ≤ K) : (model J n).Regular K := by
  refine ⟨fun x y => ?_,hopping_sym hg,fun x => (rows hg hz x).trans hk,
    fun _ _ h => linked h,fun x => (pair_bounds x).1⟩
  simp only [model,hopping,single]
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (factor_nn hg x s i j) (by unfold point; split <;> norm_num)

theorem compatible {K : ℝ} (hr : (model J n).Regular K) : (model J n).Compatible 2 := by
  apply integral_compatible hr
  intro x i
  refine ⟨((x.val true i).toNat:ℤ)-(x.val false i).toNat,?_⟩
  simp [model,spin,N]

end Ohmic.Fock.Hard
