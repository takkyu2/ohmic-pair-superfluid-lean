module

public import Ohmic.BadWalk

/-! A finite edge clock measured by its number of marks. All sites have the same normalization at rest. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

def cap : ℝ := 2^27

def allowance : ℝ := 1/65536

def rest (N : Ω → ℕ) (u : Ω) := bit (N u = 0)

def count (H : E → Finset V) (N : Ω → ℕ) (v : V) (x : E → Ω) :=
  ∑ e ∈ Thin.incident H v, N (x e)

def clear (H : E → Finset V) (N : Ω → ℕ) (v : V) (x : E → Ω) :=
  ∀ e ∈ Thin.incident H v, N (x e) = 0

structure Modest (H : E → Finset V) (N : Ω → ℕ) (C : ℝ) (R : V → (E → Ω) → ℝ) : Prop where
  uses : ∀ i, Uses (Thin.incident H i) (R i)
  unit : ∀ i x, clear H N i x → R i x = 1
  nn : ∀ i x, 0 ≤ R i x
  bound : ∀ i x, R i x ≤ C * 16 ^ count H N i x

structure Small (H : E → Finset V) (N : Ω → ℕ) [Fintype Ω] (p : Ω → ℝ) : Prop where
  ends : ∀ e, (H e).card = 2
  degree : ∀ v, (Thin.incident H v).card ≤ 6
  nn : ∀ u, 0 ≤ p u
  unit : ∑ u, p u * rest N u ^ 2 = 1
  tilt : ∑ u, p u * (cap ^ N u) ^ 2 ≤ 2

variable {v : V} {x y : E → Ω}

omit [DecidableEq E] in
theorem count_uses (H : E → Finset V) (N : Ω → ℕ) (v : V) :
    Uses (Thin.incident H v) (count H N v) :=
  fun _ _ h => sum_congr rfl fun e he => congrArg N (h e he)

omit [DecidableEq E] in
theorem count_zero : count H N v x = 0 ↔ clear H N v x :=
  Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)

omit [DecidableEq E] in
theorem ref_clear (h : clear H N v x) : ref H (rest N) v x = 1 := by
  rw [ref,center,prod_eq_one (f:=fun e => rest N (x e)) (fun e he => bit_true (h e he)),Complex.ofReal_one]

omit [DecidableEq E] in
theorem ref_busy (h : ¬clear H N v x) : ref H (rest N) v x = 0 := by
  unfold clear at h
  push Not at h
  obtain ⟨e,he,hne⟩ := h
  rw [ref,center,prod_eq_zero he (bit_false hne),Complex.ofReal_zero]

theorem charge {k : ℕ} (hk : 0 < k) :
    128*(16:ℝ)^k ≤ allowance * cap^k := by
  have hb : 65536*128 ≤ ((8388608:ℝ)^k) :=
    le_trans (by norm_num : (65536:ℝ)*128 ≤ 8388608^1)
      (pow_le_pow_right₀ (by norm_num) hk)
  rw [show cap = 8388608*(16:ℝ) by norm_num [cap],mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold allowance; linarith) (by positivity)

end Ohmic.Phase.Clock.Dyson.Hot
