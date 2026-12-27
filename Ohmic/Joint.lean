module

public import Ohmic.Regroup

/-! From a small centered star to simultaneous exponential bounds on an arbitrary finite torus. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {V E Ω : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {H : E → Finset V} {F : V → (E → Ω) → ℝ}

def priceStar (H : E → Finset V) (F : V → (E → Ω) → ℝ) (v : V) :=
  rms (smooth (Thin.incident H v) (fun y => ∏ j ∈ ball H v, F j y))

theorem reserve {r M a : ℝ} {n k : ℕ}
    (hm : 1 ≤ M) (ha : 0 ≤ a) (hr : 0 < r) (hu : r ≤ 1)
    (hs : a*M^(7*49) ≤ r^49) (hk : n ≤ 49*k) :
    a^k*M^(7*n) ≤ r^n := by
  have hb := pow_le_pow_right₀ hm (Nat.mul_le_mul_left 7 hk)
  have hp := pow_le_pow_left₀ (mul_nonneg ha (pow_nonneg (by linarith) _)) hs k
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_assoc] at hp
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg ha k)).trans
    (hp.trans (pow_le_pow_of_le_one hr.le hu hk))

theorem neutral_rms : rms (fun _ : E → Ω => (1:ℝ)) = 1 := by simp [rms,mean_const]

theorem joint (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (hf : ∀ i, Uses (Thin.incident H i) (F i)) (hn : ∀ i y, 0 ≤ F i y)
    {S : Finset V} {r M a : ℝ} (hm : 1 ≤ M) (ha : 0 ≤ a) (hr : 0 < r) (hu : r ≤ 1)
    (hs : a*M^(7*49) ≤ r^49)
    (h₀ : ∀ i, i ∉ halo H S → rms (F i) ≤ 1)
    (h₁ : ∀ i, rms (F i) ≤ M) (h₂ : ∀ i ∈ S, priceStar H F i ≤ a) :
    mean (fun x => ∏ i, F i x) ≤ r^S.card := by
  obtain ⟨U,hU,hsep,hk⟩ := packing hc hz S
  let z (i : V) := rms (cooked H U F i)
  have zn (i : V) : 0 ≤ z i := rms_nn _
  have zc (i : V) (hi : i ∈ U) : z i ≤ a := by
    have he : z i = priceStar H F i := by
      unfold z cooked chunk
      rw [internal,ite_eq_left hi,center hsep hi]
      rfl
    exact he ▸ h₂ i (hU hi)
  have zo (i : V) (hi : i ∉ U) : z i ≤ M ∧ (i ∉ halo H S → z i ≤ 1) := by
    unfold z
    rcases cooked_eq (F:=F) (H:=H) hi with e | e
    · rw [e]
      exact ⟨h₁ i,h₀ i⟩
    rw [e,neutral_rms]
    exact ⟨hm,fun _ => le_rfl⟩
  refine (grouped hc hf hn hsep).trans ?_
  change (∏ i, z i) ≤ _
  rw [← prod_sdiff (subset_univ U),mul_comm]
  refine le_trans ?_ (reserve hm ha hr hu hs hk)
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => zn _) (pow_nonneg ha _)
  · rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => zn _) zc
  let T := univ \ U
  rw [← prod_inter_mul_prod_sdiff T (halo H S) z]
  have hm₀ : 0 ≤ M := by linarith
  have hi : (∏ i ∈ T ∩ halo H S, z i) ≤ M^(7*S.card) := by
    refine le_trans ?_ (pow_le_pow_right₀ hm
      ((card_le_card (inter_subset_right (s₁:=T))).trans (halo_card hc hz S)))
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => zn _) fun i h =>
      (zo i (mem_sdiff.mp (mem_inter.mp h).1).2).1
  refine (mul_le_of_le_one_right (prod_nonneg fun _ _ => zn _) ?_).trans hi
  apply le_trans (b:=∏ _i ∈ T \ halo H S, (1:ℝ))
  · exact Finset.prod_le_prod₀ (fun _ _ => zn _) fun i h =>
      (zo i (Finset.mem_sdiff.mp (show i ∈ univ \ U from (Finset.mem_sdiff.mp h).1)).2).2 (mem_sdiff.mp h).2
  simp

end Tensor

end Phase
end Ohmic
