module

public import Ohmic.Intervals

/-! Volume-independent local bounds for actual single-hop weights with the full Ohmic kernel. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {I X V E : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype E]

def tested (u : X → ℝ) (p : X → Prop) (i : I) (j : I) (x : X) :=
  if j = i then u x * bit (p x) else u x

theorem one_test {u : X → ℝ} (p : X → Prop) (hu : ∀ x, 0 ≤ u x)
    {m r : ℝ} (hm : 1 ≤ m) (ha : ∑ x, u x ≤ m) (hb : ∑ x, u x * bit (p x) ≤ r) (i : I) :
    ∑ x : I → X, ((∏ j, u (x j)) * bit (p (x i))) ≤ r * m ^ Fintype.card I := by
  have he (x : I → X) :
      (∏ j, u (x j)) * bit (p (x i)) = ∏ j, tested u p i j (x j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => tested u p i j (x j))
      (mem_univ i),mul_right_comm]
    congr 1
    · simp [tested]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
  simp only [he,← Fintype.prod_sum (tested u p i)]
  have hi (j : I) : 0 ≤ ∑ x, tested u p i j x :=
    sum_nonneg fun x _ => by unfold tested; split <;>
      first | exact hu x | exact mul_nonneg (hu x) (bit_nn _)
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have hr : 0 ≤ r := le_trans (sum_nonneg fun x _ => mul_nonneg (hu x) (bit_nn _)) hb
  apply mul_le_mul (by simpa [tested] using hb) _ (prod_nonneg fun i _ => hi i) hr
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => hi i) (g:=fun _ => m) ?_) ?_
  · exact fun j hj => by simpa [tested,(mem_erase.mp hj).1] using ha
  rw [prod_const]
  exact pow_le_pow_right₀ hm (card_le_univ _)

omit [DecidableEq I] in
theorem either (p : I → Prop) : bit (∃ i, p i) ≤ ∑ i, bit (p i) := by
  by_cases h : ∃ i, p i
  · rw [bit_true h]
    obtain ⟨i,hi⟩ := h
    have := single_le_sum (f:=fun i => bit (p i)) (fun _ _ => bit_nn _) (mem_univ i)
    rwa [bit_true hi] at this
  rw [bit_false h]
  exact sum_nonneg fun _ _ => bit_nn _

theorem any_test {u : X → ℝ} (p : X → Prop) (hu : ∀ x, 0 ≤ u x)
    {m r : ℝ} (hm : 1 ≤ m) (ha : ∑ x, u x ≤ m) (hb : ∑ x, u x * bit (p x) ≤ r) :
    ∑ x : I → X, ((∏ j, u (x j)) * bit (∃ i, p (x i))) ≤
      (Fintype.card I:ℝ) * (r * m ^ Fintype.card I) := by
  have hh := sum_le_sum (s:=univ) fun i _ => one_test p hu hm ha hb (i : I)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  refine le_trans (sum_le_sum fun y _ => ?_) hh
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (either _) (prod_nonneg fun j _ => hu _)

variable {w T J : ℝ} {b n : ℕ} {d : E → Mark → V → ℤ}
    {t : Time (bins b) n → ℝ}

theorem thermal_mass (h : Range b n T) (hj : 0 < J)
    (hm : 12 * (Fintype.card E:ℝ) * J ≤ T) (hd : ∀ e m, d e m ≠ 0)
    (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    ∑ x, damped d w (strength b) J t x ≤ envelope T := by
  let _ : NeZero b := ⟨h.pos.ne'⟩
  refine le_trans (sum_le_sum fun i _ => microscopic_pin hw hu ht h.cp hj.le d i) ?_
  rw [← Fintype.prod_sum (fun (_ : Fin (bins b)) (x : Trace E n) => anchored d (strength b) (bins b) J x),
    prod_const,card_univ,Fintype.card_fin]
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ => anchor_nn h.normal hj.le i)
    (anchored_sum h.normal h.t hj hm hd) _).trans h.bulk

def defect (d : E → Mark → V → ℤ) {B : ℕ} (x : Record E B n) := ∃ i, irregular d (x i)

theorem thermal_defect (h : Range b n T) (hj : 0 < J)
    (hm : 12 * (Fintype.card E:ℝ) * J ≤ T) (hd : ∀ e m, d e m ≠ 0)
    (hw : 0 < w) (hu : w < 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    ∑ x, damped d w (strength b) J t x * bit (defect d x) ≤
      4 * Real.exp (17*T^2) * envelope T / b := by
  let _ : NeZero b := ⟨h.pos.ne'⟩
  have hh := any_test (I:=Fin (bins b)) (irregular d)
    (fun x => anchor_nn h.normal hj.le x) h.base
    (anchored_sum h.normal h.t hj hm hd) (anchor_bad h.normal h.t hj h.one hm hd h.tilted)
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (microscopic_pin hw hu ht h.cp hj.le d x) (bit_nn _)) (hh.trans ?_)
  rw [Fintype.card_fin,cast_bins,le_div_iff₀ h.bp]
  have hh' := mul_le_mul h.rare h.bulk (pow_nonneg (full_nn ..) _)
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  rw [cast_bins] at hh'
  linarith only [hh']

end Clock

end Phase
end Ohmic
