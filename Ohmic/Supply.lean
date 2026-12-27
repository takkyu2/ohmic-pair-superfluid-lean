module

public import Ohmic.Residues
public import Ohmic.Ceiling

/-! Every residue class can be paid simultaneously at a sufficiently fine time mesh. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Bessel

variable {b n N K k : ℕ} {J a f v t r L w T δ : ℝ} {τ : Time (bins b) n → ℝ}

def screen (K N : ℕ) (j : ℤ) (x : Stream b n) :=
  if j.natAbs ≤ N then lowWord K N x ∧ flux true x = j else train j x

def chargePrice (a f : ℝ) (N : ℕ) (j : ℤ) := if j.natAbs ≤ N then a else f

def pool (b n K N : ℕ) (J a f v : ℝ) (j : ℤ) :=
  ∑ x : Tape b n, mass b J (chargePrice a f N j) v x * bit (screen K N j x)

theorem screen.flux {j : ℤ} {x : Stream b n} (h : screen K N j x) : Clock.flux true x = j := by
  unfold screen at h
  split at h
  · exact h.2
  exact h.1 true

theorem screen.count {j : ℤ} {x : Stream b n} (h : screen K N j x) (hx : ¬lowWord K N x) :
    N ≤ visits x := by
  unfold screen at h
  split at h
  · exact (hx h.1).elim
  rename_i hi
  exact (le_of_not_ge hi).trans h.2.1

def paidOff (b n K N k : ℕ) (J a f v t r L : ℝ) :=
  ∀ j, L * wrapped t r k j ≤ pool b n K N J a f v j

theorem pool_nn (b n K N : ℕ) (hj : 0 < J) (a f v : ℝ) (j : ℤ) :
    0 ≤ pool b n K N J a f v j :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (bare_nn _ hj.le _) (sq_nonneg _)) (bit_nn _)

theorem enough_all (hb : 0 < b) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ N, 0 < N → N ≤ k → Enough (bins b*n) N (reorg b) := by
  filter_upwards [eventually_ge_atTop (16*k*reorg b)] with n hn
  intro N hN hNk
  have hb' : 0 < bins b := pow_pos hb _
  exact ⟨hN,reorg_pos hb,
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hNk))
      (hn.trans (Nat.le_mul_of_pos_left n hb'))⟩

theorem pool_ready (h : Warm b n (4*J) T w τ) (hw : w ≤ 1/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 3/4 ≤ a) (hf : 0 < f) (ht : 0 < t)
    (he : t ≤ effective b n (J*v^2) a)
    (hδ : bernoulliError (bins b) t + envelope T / 2^K ≤ δ)
    (hlo : ∀ j : ℤ, j.natAbs ≤ N → L * wrapped t r k j ≤ Real.exp (2*t)*I t j - δ)
    (hhi : ∀ j : ℤ, N ≤ j.natAbs →
      L * wrapped t r k j ≤ (capacity J f v/(j.natAbs:ℝ)^2)^j.natAbs)
    (hen : ∀ i, 0 < i → i ≤ k → Enough (bins b*n) i (reorg b)) :
    paidOff b n K N k J a f v t r L := by
  intro j
  have hj : 0 < J := by linarith [h.j]
  by_cases hu : j.natAbs ≤ k
  · unfold pool
    by_cases hx : j.natAbs ≤ N
    · simp only [chargePrice,screen,ite_eq_left hx]
      exact (hlo j hx).trans ((by linarith only [hδ] :
        _ ≤ Real.exp (2*t) * I t j - bernoulliError (bins b) t - envelope T / 2^K).trans
        (low_mass_bound h hw hv hv' ha ht he hx K))
    simp only [chargePrice,screen,ite_eq_right hx]
    exact (hhi j (by omega)).trans (train_signed j (hen _ (by omega) hu) hf hj v)
  rw [wrapped_out t r (lt_of_not_ge hu),mul_zero]
  exact pool_nn _ _ _ _ hj _ _ _ _

end Clock

end Phase
end Ohmic
