module

public import Ohmic.Fourier
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Odd phase grids enforce exact integer conservation in the limit. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

open Fock Finset

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

variable {A J : Type} [Fintype J]

abbrev Mesh (k : ℕ) := ZMod (2*k+1)

def root (k : ℕ) : Ch (Mesh k) := ZMod.stdAddChar

theorem root_trivial {k : ℕ} {j : ℤ} :
    (root k)^j = 1 ↔ (j : Mesh k) = 0 := by
  constructor
  · intro h
    apply (AddChar.IsPrimitive.zmod_char_eq_one_iff _ (ZMod.isPrimitive_stdAddChar _) _).mp
    have hh := congrArg (fun χ : Ch (Mesh k) => χ 1) h
    simpa only [root,AddChar.zpow_apply,← AddChar.map_zsmul_eq_zpow,
      zsmul_eq_mul,mul_one,one_apply] using hh
  · intro h
    apply AddChar.ext
    intro x
    rw [AddChar.zpow_apply,← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,h,zero_mul,
      AddChar.map_zero_eq_one,one_apply]

def harmonic (k : ℕ) (q : J → ℤ) : Ch (J → Mesh k) :=
  (root k).compAddMonoidHom {
    toFun := fun θ => ∑ i, q i • θ i
    map_zero' := by simp
    map_add' := fun a b => by simp [smul_add,sum_add_distrib] }

@[simp] theorem harmonic_apply (k : ℕ) (q : J → ℤ) (θ : J → Mesh k) :
    harmonic k q θ = root k (∑ i, q i • θ i) := rfl

theorem harmonic_trivial (k : ℕ) (q : J → ℤ) :
    harmonic k q = 1 ↔ ∀ i, (q i : Mesh k) = 0 := by
  constructor
  · intro h i
    apply root_trivial.mp
    apply AddChar.ext
    intro x
    have hh := congrArg (fun χ : Ch (J → Mesh k) => χ (fun j => if j = i then x else 0)) h
    simpa only [harmonic_apply,smul_ite,smul_zero,sum_ite_eq',Finset.mem_univ,ite_true,
      AddChar.map_zsmul_eq_zpow,AddChar.zpow_apply,one_apply] using hh
  intro h
  apply AddChar.ext
  intro x
  simp [zsmul_eq_mul,h,AddChar.map_zero_eq_one]

theorem cast_event (j : ℤ) :
    ∀ᶠ k : ℕ in atTop, ((j : Mesh k) = 0 ↔ j = 0) := by
  filter_upwards [eventually_gt_atTop j.natAbs] with k hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun hj => Classical.by_contradiction fun hn => ?_,fun h => h ▸ dvd_zero _⟩
  have hh := Int.natAbs_le_of_dvd_ne_zero hj hn
  omega

theorem harmonic_event (q : J → ℤ) : ∀ᶠ k in atTop, (harmonic k q = 1 ↔ q = 0) := by
  filter_upwards [eventually_all.mpr (fun i => cast_event (q i))] with k hk
  rw [harmonic_trivial]
  simp only [hk,funext_iff,Pi.zero_apply]

def avg (f : X → ℂ) [Fintype X] : ℂ := (Fintype.card X : ℂ)⁻¹ * ∑ x, f x

theorem avg_character [Fintype X] (χ : Ch X) : avg χ = bit (χ = 1) := by
  by_cases h : χ = 1
  · have h0 : (Fintype.card X:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [avg,h0,h,bit]
  simp [avg,bit_false h,AddChar.sum_eq_zero_of_ne_one h]

variable {m : A → ℝ}

theorem avg_sum [Fintype X] (v : A → ℂ) (χ : A → Ch X) (hv : Summable v) :
    avg (fun x => ∑' a, v a * χ a x) = ∑' a, v a * bit (χ a = 1) := by
  have hs (x : X) : Summable (fun a => v a * χ a x) :=
    Summable.of_norm_bounded hv.norm fun a => by simp [AddChar.norm_apply]
  unfold avg
  rw [← Summable.tsum_finsetSum (f := fun x a => v a * χ a x) (fun x _ => hs x),← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [← mul_sum,mul_left_comm]
  exact congrArg (v a * ·) (avg_character _)

theorem enforce [DecidableEq J] (h : Weight m) (v : A → ℂ) (q : A → J → ℤ)
    (hv : ∀ a, ‖v a‖ ≤ m a) :
    Tendsto (fun k => avg (fun θ : J → Mesh k => ∑' a, v a * harmonic k (q a) θ))
      atTop (𝓝 (∑' a, v a * bit (q a = 0))) := by
  simp only [avg_sum v _ (Summable.of_norm_bounded h.sum hv)]
  apply tendsto_tsum_of_dominated_convergence h.sum
  · intro a
    exact tendsto_const_nhds.congr' ((harmonic_event (q a)).mono fun k he => by simp [he])
  exact .of_forall fun k a => by
    by_cases he : harmonic k (q a) = 1
    · simpa only [bit_true he,Complex.ofReal_one,mul_one] using hv a
    simpa only [bit_false he,Complex.ofReal_zero,mul_zero,norm_zero] using h.nn a

end Phase
end Ohmic
