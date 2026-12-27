module

public import Ohmic.HotRaise

/-! A long path avoiding resting sites is exponentially unlikely, with no independence assumption. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

variable [Fintype V] [Fintype Ω] {B : V → Finset V}

def sleeping (H : E → Finset V) (N : Ω → ℕ) (x : E → Ω) := univ.filter fun i => clear H N i x

def track (p : Ω → ℝ) (R : V → (E → Ω) → ℝ) (F : (E → Ω) → Prop) :=
  ∑ x, stateWeight p R x * bit (F x)

def journey (H : E → Finset V) (N : Ω → ℕ) (B : V → Finset V) (n : ℕ)
    (v : V) (S : Finset V) (x : E → Ω) :=
  walk B n v (S ∪ sleeping H N x)

theorem step (h : Small H N p) (hr : Modest H N 4 R) (B : V → Finset V) (n : ℕ)
    (v : V) (S : Finset V) :
    32 * track p (raise H N R S) (journey H N B (n+1) v S) ≤
      ∑ i ∈ B v, track p (raise H N R (insert v S)) (journey H N B n i (insert v S)) := by
  rw [track,mul_sum]
  simp only [track]
  rw [sum_comm (s:=B v)]
  refine sum_le_sum fun x _ => ?_
  have hn := state_nn h.nn (hr.raised (insert v S)) x
  by_cases he : journey H N B (n+1) v S x
  · rw [bit_true he,mul_one]
    obtain ⟨hv,i,hi,hx⟩ := he
    have hs : v ∉ S := fun hm => hv (mem_union_left _ hm)
    have hc : ¬clear H N v x := fun hm => hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hm⟩))
    have hi' : journey H N B n i (insert v S) x := by
      simpa only [journey,insert_union] using hx
    rw [← state_raise hs hc]
    exact le_trans (by rw [bit_true hi',mul_one])
      (single_le_sum (f:=fun j => stateWeight p (raise H N R (insert v S)) x *
        bit (journey H N B n j (insert v S) x)) (fun _ _ => mul_nonneg hn (bit_nn _)) hi)
  rw [bit_false he,mul_zero,mul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg hn (bit_nn _)

theorem walk_bound (h : Small H N p) (hr : Modest H N 4 R) (hb : ∀ v, (B v).card ≤ 7)
    (n : ℕ) (v : V) (S : Finset V) :
    track p (raise H N R S) (journey H N B n v S) ≤
      (1/2:ℝ)^n * part p (raise H N R S) := by
  induction n generalizing v S with
  | zero => simp [track,part,journey,walk,bit_true]
  | succ n ih =>
    have ha := step h hr B n v S
    have hz := h.compare (hr.raised (insert v S)) (hr.raised S) (swap_raise _ _ _ S v)
    have he := ha.trans (sum_le_card_nsmul _ _ _ (fun i _ => ih i (insert v S)))
    rw [nsmul_eq_mul] at he
    have hn (T : Finset V) : 0 ≤ part p (raise H N R T) :=
      sum_nonneg fun _ _ => state_nn h.nn (hr.raised T) _
    have h7 : ((B v).card:ℝ) ≤ 7 := by exact_mod_cast hb v
    have hp := he.trans (mul_le_mul h7 (mul_le_mul_of_nonneg_left hz (by positivity))
      (mul_nonneg (by positivity) (hn _)) (by norm_num))
    rw [pow_succ]
    linarith only [hp,mul_nonneg (show (0:ℝ) ≤ (1/2)^n by positivity) (hn S)]

end Ohmic.Phase.Clock.Dyson.Hot
