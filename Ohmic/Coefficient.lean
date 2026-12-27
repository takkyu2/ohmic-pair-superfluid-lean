module

public import Ohmic.Calor

/-! Uniform Fourier control transfers to each signed pair-current coefficient. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {A : Type} {w : A → ℝ} {q : A → ℤ} {p : (k : ℕ) → (Unit → Mesh k) → ℝ}
    {L t δ : ℝ}

def testAngle (k : ℕ) := harmonic k (fun _ : Unit => 1)

theorem test_power (k : ℕ) (j : ℤ) : testAngle k ^ j = harmonic k (fun _ : Unit => j) := by
  apply AddChar.ext
  intro x
  simp [testAngle,AddChar.zpow_apply,← AddChar.map_zsmul_eq_zpow]

theorem extract (hw : Weight w)
    (hp : ∀ k, Expansion (p k) w (fun a => testAngle k ^ q a)) (j : ℤ) :
    Tendsto (fun k => mean (fun x => p k x * cs (harmonic k (fun _ => -j)) x)) atTop
      (𝓝 (∑' a, w a * bit (q a = j))) := by
  simp only [test_power] at hp
  have hh := mesh_fix (D:=fun a _ => q a) hw hp (fun _ => -j)
  have he := (Complex.continuous_re.tendsto _).comp hh
  have hz (a : A) : ((fun _ : Unit => q a) + fun _ => -j) = 0 ↔ q a = j := by
    simp [funext_iff,← sub_eq_add_neg,sub_eq_zero]
  simpa only [Function.comp_def,avg_re,atCharge,hz,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,cs] using he

theorem bessel_extract (ht : 0 < t) (j : ℤ) :
    Tendsto (fun k => mean (fun x => Real.exp (2*t*cs (testAngle k) x) *
      cs (harmonic k (fun _ => -j)) x)) atTop (𝓝 (Bessel.I t j)) := by
  have h := extract (p:=fun k x => Real.exp (2*t*cs (testAngle k) x))
    (q:=id) (Bessel.weight ht) (fun k => Bessel.expansion ht (testAngle k)) j
  simpa [bit] using h

theorem extract_lower (hw : Weight w)
    (hp : ∀ k, Expansion (p k) w (fun a => testAngle k ^ q a)) (ht : 0 < t)
    (hd : ∀ k x, |L * Real.exp (2*t*cs (testAngle k) x) - p k x| ≤ δ) (j : ℤ) :
    L * Bessel.I t j - δ ≤ ∑' a, w a * bit (q a = j) := by
  refine le_of_tendsto_of_tendsto (((bessel_extract ht j).const_mul L).sub_const δ)
    (extract hw hp j) (.of_forall fun k => ?_)
  dsimp only
  rw [← meanL,sub_le_iff_le_add',← mean_const (B:=Unit → Mesh k) δ,← avg_add]
  refine mean_mono fun x => ?_
  have h₀ := le_trans (le_abs_self ((L * Real.exp (2*t*cs (testAngle k) x) - p k x) *
    cs (harmonic k (fun _ : Unit => -j)) x))
    (le_trans (le_of_eq (abs_mul ..))
      ((mul_le_of_le_one_right (abs_nonneg _) (cs_abs _ _)).trans (hd k x)))
  linarith only [h₀]

end Clock

end Phase
end Ohmic
