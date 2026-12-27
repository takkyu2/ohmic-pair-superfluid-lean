module

public import Ohmic.Probe

/-! Annealed bond deletion. The comparison uses only the single-update ratios for the zero-field masses. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Probe
variable {E X : Type} [Fintype E] [AddCommGroup X] [Fintype X] [DecidableEq E]

def diluted (k : E → X → ℝ) (d : ℝ) (x : X) := ∏ i, (k i x + d)
def coeff (d : ℝ) (s : Finset E) := d ^ (Finset.univ \ s).card

variable (P : Probe X) {k : E → X → ℝ} {d a b : ℝ}

omit [Fintype X] [AddCommGroup X] in
theorem expand (k : E → X → ℝ) (d : ℝ) :
    diluted k d = ∑ s, coeff d s • edgeSet k s := by
  funext x
  simp only [diluted,prod_add,prod_const,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,coeff,edgeSet]
  exact sum_congr rfl fun s _ => mul_comm _ _

omit [Fintype X] in
theorem close (hk : ∀ i x, 0 < k i x) (hb : ∀ i x, k i x ≤ b)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a*b ≤ d) :
    Odds.low (fun s => coeff d s * price P k s) a := by
  intro i s hi
  have he : coeff d s = d * coeff d (insert i s) := by
    have hi' : i ∈ Finset.univ \ s := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    have hh : (Finset.univ \ s).card = (Finset.univ \ insert i s).card+1 := by
      rw [show Finset.univ \ insert i s = (Finset.univ \ s).erase i by
        ext j; simp [not_or],card_erase_of_mem hi']
      have := Finset.card_pos.mpr ⟨_,hi'⟩
      omega
    rw [coeff,coeff,hh,pow_succ']
  dsimp only
  rw [he,mul_left_comm, mul_comm d, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _)
  exact (mul_le_mul_of_nonneg_left (P.price_add hk hb hi) ha).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right had (P.price_pos hk s).le)

theorem anneal (hk : ∀ i x, 0 < k i x) (ht : ∀ i, Twin (k i)) (hs : ∀ i, Safe (k i))
    (hb : ∀ i x, k i x ≤ b) (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a*b ≤ d)
    {w : Finset E → X → ℝ} (hn : ∀ s, 0 ≤ P.z (w s)) (hw : Odds.high (fun s => P.z (w s)) a)
    (he : ∀ s, ∃ r, Safe r ∧ w s = edgeSet k s * r) :
    P.z (∑ s, w s) * P.n (diluted k d) ≤ P.z (diluted k d) * P.n (∑ s, w s) := by
  have hq (s : Finset E) : 0 ≤ coeff d s * price P k s :=
    mul_nonneg (pow_nonneg hd _) (P.price_pos hk s).le
  have hi := Odds.order ha Finset.univ (P.value_mono hk ht hs) hn hq (fun i _ => hw i)
    (fun i _ => P.close hk hb ha hd had i)
  have hv (s : Finset E) : coeff d s * price P k s * value P k s =
      coeff d s * P.n (edgeSet k s) := by rw [mul_assoc,price_mul P hk]
  simp only [hv] at hi
  rw [expand]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact hi.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => P.value_lower hk ht s (he s))
    (sum_nonneg fun s _ => hq s))

omit [Fintype X] [Fintype E] [DecidableEq E] in
theorem compare_sum (hk : ∀ i x, 0 < k i x) (ht : ∀ i, Twin (k i))
    (s : Finset E) {w : X → ℝ} (he : ∃ r, Safe r ∧ w = edgeSet k s * r) :
    P.z w * P.n (edgeSet k s) ≤ P.z (edgeSet k s) * P.n w := by
  have h := P.value_lower hk ht s he
  rw [value,← mul_div_assoc,div_le_iff₀ (P.price_pos hk _),mul_comm (P.n w)] at h
  exact h

end Probe

end Phase
end Ohmic
