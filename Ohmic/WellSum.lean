module

public import Ohmic.Height

/-! Normalization for a quadratic well one unit below the occupation cutoff. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

variable {γ l : ℝ}

def upper (γ : ℝ) (m : ℕ) := Real.exp (-(γ * ((m-1:ℕ):ℝ)^2))
def denom (γ : ℝ) := ∑' m, upper γ m

theorem upper_pos (γ : ℝ) (m) : 0 < upper γ m := Real.exp_pos _

theorem upper_le (hg : 0 < γ) (m) : upper γ m ≤ 1 :=
  Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))

theorem upper_sum (hg : 0 < γ) : Summable (upper γ) := by
  rw [← summable_nat_add_iff 1]
  have h : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => (upper_pos _ _).le) (fun n => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos _).le h)
  rw [upper,← Real.exp_nat_mul,Real.exp_le_exp]
  simp only [Nat.add_sub_cancel]
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide) n : n ≤ n^2)
  linarith only [mul_le_mul_of_nonneg_left hn hg.le]

theorem denom_pos (hg : 0 < γ) : 0 < denom γ :=
  (upper_pos _ 0).trans_le ((upper_sum hg).le_tsum _ fun _ _ => (upper_pos ..).le)

theorem upper_part (hg : 0 < γ) (H : ℕ) :
    ∑ m ∈ range H, upper γ m ≤ denom γ :=
  (upper_sum hg).sum_le_tsum _ fun _ _ => (upper_pos ..).le

theorem denom_large (R : ℝ) : ∀ᶠ γ : ℝ in 𝓝[>] 0, R < denom γ := by
  obtain ⟨H,hH⟩ := exists_nat_gt R
  have hc : Continuous (fun z => ∑ m ∈ range H, upper z m) := by unfold upper; fun_prop
  have h₀ : R < ∑ m ∈ range H, upper 0 m := by simpa [upper] using hH
  filter_upwards [self_mem_nhdsWithin,(hc.continuousWithinAt (s:=Set.Ioi 0)).eventually
    (lt_mem_nhds h₀)] with γ hg he
  exact he.trans_le (upper_part hg _)

theorem upper_window (hl : l < 1) (D : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ H : ℕ, l * denom γ < ∑ m ∈ range H, upper γ (m+D) := by
  obtain ⟨γ,hg,he⟩ := ((eventually_mem_nhdsWithin).and (denom_large (D/(1-l)))).exists
  have hg' : 0 < γ := hg
  have hs := upper_sum hg'
  have hh : ∑ m ∈ range D, upper γ m ≤ (D:ℝ) := by
    simpa using sum_le_sum (s:=range D) fun m _ => upper_le hg' m
  have hδ := (div_lt_iff₀ (sub_pos.mpr hl)).mp he
  have hd : l * denom γ < ∑' m, upper γ (m+D) := by
    have ha : ∑ m ∈ range D, upper γ m + ∑' m, upper γ (m+D) = denom γ :=
      hs.sum_add_tsum_nat_add D
    linarith
  obtain ⟨H,hH⟩ := (((summable_nat_add_iff D).mpr hs).hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds hd)).exists
  exact ⟨γ,hg',H,hH⟩

end Well

end Clock

end Phase
end Ohmic
