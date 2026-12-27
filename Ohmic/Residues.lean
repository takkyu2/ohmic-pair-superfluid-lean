module

public import Ohmic.Tails

/-! Exactly sum all charges in each odd angular residue class. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Bessel

variable {t r L : ℝ} {k : ℕ} {j : ℤ}

def residue (k : ℕ) (j : ℤ) : ℤ := ((↑(j + k) : Mesh k).val : ℤ) - k

theorem residue_bound (k : ℕ) (j : ℤ) : (residue k j).natAbs ≤ k := by
  have h := ZMod.val_lt (↑(j+k) : Mesh k)
  unfold residue
  omega

theorem residue_mod (k : ℕ) (j : ℤ) : (residue k j : Mesh k) = j := by
  simp [residue]

theorem residue_eq (h : j.natAbs ≤ k) : residue k j = j := by
  let u := (j + (k:ℤ)).toNat
  have he : (u:ℤ) = j+k := Int.toNat_of_nonneg (by omega)
  have hh : u < 2*k+1 := by omega
  unfold residue
  rw [← he,Int.cast_natCast,ZMod.val_natCast_of_lt hh,he]
  omega

theorem residue_le (k : ℕ) (j : ℤ) : (residue k j).natAbs ≤ j.natAbs := by
  by_cases h : j.natAbs ≤ k
  · rw [residue_eq h]
  exact (residue_bound ..).trans (le_of_not_ge h)

def wrapped (t r : ℝ) (k : ℕ) (j : ℤ) :=
  ∑' i : ℤ, core t r i * bit (residue k i = j)

theorem wrapped_push (ht : 0 < t) (hr : 0 < r) (k : ℕ) :
    Push (core t r) (residue k) (wrapped t r k) :=
  fun _ => ((core_weight ht hr).mask _).sum.hasSum

theorem wrapped_weight (ht : 0 < t) (hr : 0 < r) (k : ℕ) :
    Weight (wrapped t r k) := (wrapped_push ht hr k).weight (core_weight ht hr)

theorem wrapped_out (t r : ℝ) (h : k < j.natAbs) : wrapped t r k j = 0 := by
  have he (i : ℤ) : residue k i ≠ j := fun he =>
    (not_lt.mpr (residue_bound k i)) (by rwa [he])
  simp [wrapped,bit_false (he _)]

theorem wrapped_limit (ht : 0 < t) (hr : 0 < r) (j : ℤ) :
    Tendsto (fun k => wrapped t r k j) atTop (𝓝 (core t r j)) := by
  have h : Tendsto (fun k => wrapped t r k j) atTop
      (𝓝 (∑' i : ℤ, core t r i * bit (i = j))) := by
    apply tendsto_tsum_of_dominated_convergence (core_weight ht hr).sum
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop i.natAbs] with k hk
      rw [residue_eq hk]
    refine .of_forall fun k i => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (core_pos ht hr i).le (bit_nn _))]
    exact mul_le_of_le_one_right (core_pos ht hr i).le (bit_le _)
  simpa [bit] using h

theorem wrapped_low (ht : 0 < t) (hr : 0 < r) (hl : 0 < L) (hu : L < Real.exp (2*t)) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ j : ℤ, j.natAbs ≤ N →
      L * wrapped t r k j ≤ Real.exp (2*t) * I t j - δ := by
  let s := Icc (-(N:ℤ)) (N:ℤ)
  have he (i : s) : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ᶠ k in atTop,
      L * wrapped t r k i ≤ Real.exp (2*t) * I t i - δ := by
    have hh : L * core t r i < Real.exp (2*t)*I t i :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (core_bound ht hr _) hl.le)
        (mul_lt_mul_of_pos_right hu (pos ht _))
    filter_upwards [gt_mem_nhds (sub_pos.mpr hh)] with δ hδ
    exact (((wrapped_limit ht hr i).const_mul L).eventually
      (gt_mem_nhds (show L * core t r i < Real.exp (2*t)*I t i - δ by linarith))).mono
        (fun k hk => le_of_lt hk)
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : s, ∀ᶠ k in atTop,
      L * wrapped t r k i ≤ Real.exp (2*t) * I t i - δ :=
    (eventually_all.mpr he).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hp⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ,hp,?_⟩
  filter_upwards [eventually_all.mpr hδ] with k hk
  intro j hj
  exact hk ⟨j,mem_Icc.mpr (by omega)⟩

theorem wrapped_high (ht : 0 < t) (hr : 0 < r) (hl : 0 < L) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ k (j : ℤ), N ≤ j.natAbs →
    L * wrapped t r k j ≤ (c/(j.natAbs:ℝ)^2)^j.natAbs := by
  obtain ⟨M,h⟩ := eventually_atTop.1 (high_budget ht hr hl hc)
  filter_upwards [eventually_ge_atTop M] with N hN
  intro k j hj
  exact h _ (hN.trans hj) (fun i => residue k i = j) fun i he => he ▸ residue_le k i

end Bessel

end Phase
end Ohmic
