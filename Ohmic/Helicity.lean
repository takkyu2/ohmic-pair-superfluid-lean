module

public import Ohmic.MomentTail

/-! Size-scaled winding second moments. The volume cancels against the cost of a distributed seam. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [DecidableEq I] {n : ℕ} {b : E → V × V} {dir : E → I} {π : I → V → Coord n}
    {m : Matter} {c : Scheme m} {ρ r q : ℝ}
    {H : E → Finset V} {A : E → V → ℤ}

def stiffness (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (n : ℕ)
    (s : Bool) (a : E → ℤ) :=
  (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * msq H A m s a

def roof (c : Scheme m) (ρ r : ℝ) :=
  (256*Real.exp (cost c.T ρ * r^2)+1/2) / r^2

theorem stiffness_nn (H : E → Finset V) (A : E → V → ℤ) (hm : m.Proper)
    (n : ℕ) (s : Bool) (a : E → ℤ) :
    0 ≤ stiffness H A m n s a :=
  mul_nonneg (by positivity) (msq_nn _ _ hm _ _)

theorem stiffness_bound [Nonempty V] (hc : c.works q) (hw : Wires H (flowCharge b))
    (hb : Budget c ρ r) (h : Axes n b dir π) (s : Bool) (i : I)
    {P : ℝ} (hp : 0 < P) (hP : chance H (flowCharge b) m s (seamAt b dir π i) ≤ P) :
    stiffness H (flowCharge b) m n s (seamAt b dir π i) ≤ roof c ρ r * Real.sqrt P := by
  let V₀ : ℝ := Fintype.card V
  have hv : 1 ≤ V₀ := by
    unfold V₀
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hv' : 0 < V₀ := by linarith
  have hr := hb.positive
  let t := r / Real.sqrt V₀
  have ht : |t| < edgeRadius c.T ρ := by
    rw [abs_of_pos (show 0 < t by unfold t; positivity)]
    refine (div_le_self hr.le ?_).trans_lt hb.small
    simpa using Real.sqrt_le_sqrt hv
  have he : t^2 = r^2 / V₀ := by unfold t; rw [div_pow,Real.sq_sqrt hv'.le]
  have h₁ := strip_bound hc hw hb.allow h s i ht
  have h₂ := strip_bound hc hw hb.allow h s i (v:=-t) (by rwa [abs_neg])
  rw [neg_sq,neg_mul] at h₂
  have hf : (Fintype.card V:ℝ) * t^2 = r^2 := by
    change V₀ * t^2 = _
    rw [he,mul_div_cancel₀ _ hv'.ne']
  rw [hf] at h₁ h₂
  have hm := msq_le hc.proper hp hP h₁ h₂
  rw [mul_pow,he] at hm
  rw [stiffness,roof,div_mul_eq_mul_div _ _ (Real.sqrt P),le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hm
  unfold V₀
  ring

theorem stiffness_uniform [Nonempty V] (hc : c.works q) (hw : Wires H (flowCharge b))
    (hb : Budget c ρ r) (h : Axes n b dir π) (s : Bool) (i : I) :
    stiffness H (flowCharge b) m n s (seamAt b dir π i) ≤ roof c ρ r := by
  simpa using stiffness_bound hc hw hb h s i zero_lt_one (chance_le _ _ hc.proper _ _)

end Clock.Dyson

end Phase
end Ohmic
