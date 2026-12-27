module

public import Ohmic.Chord

/-! The charge mesh and the twist angle can both be refined along the odd denominators. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

theorem root_limit : Tendsto (fun k => Phase.root k 1) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun k => k) (fun k => by omega) tendsto_id
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ht).inv_tendsto_atTop
  have hv := (Complex.continuous_ofReal.tendsto 0).comp hu
  have hw := hv.const_mul (2 * (Real.pi:ℂ) * Complex.I)
  have h := (Complex.continuous_exp.tendsto _).comp hw
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have he := ZMod.stdAddChar_coe (N:=2*k+1) 1
  rw [Int.cast_one,Int.cast_one,mul_one] at he
  simp only [Function.comp_apply,Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_natCast,Phase.root,
    he,div_eq_mul_inv]

theorem chord_limit (j : ℤ) :
    Tendsto (fun k => chord k j) atTop (𝓝 ((j:ℝ)^2)) := by
  have ht := tendsto_finsetSum (range j.natAbs) (fun i _ => root_limit.pow i)
  simpa [chord] using ht.norm.pow 2

theorem wave_limit (j : ℤ) :
    Tendsto (fun k => cs ((Phase.root k)^j) 1) atTop (𝓝 1) := by
  have h : Tendsto increment atTop (𝓝 0) := by
    unfold increment
    simpa [Function.comp_def] using ((Complex.continuous_re.tendsto 1).comp root_limit).const_sub 1
  have ht := (h.mul (chord_limit j)).const_sub 1
  simpa only [← chord_exact,sub_sub_cancel,zero_mul,sub_zero] using ht

variable {A I : Type} [Fintype I] {w : A → ℝ} {D : A → I → ℤ} {m : A → ℤ}

def scope (D : A → I → ℤ) (k : ℕ) (a : A) := bit (harmonic k (D a) = 1)

def spectrum (w : A → ℝ) (D : A → I → ℤ) (m : A → ℤ) (k : ℕ) (a : A) :=
  w a * scope D k a * chord k (m a)

theorem scope_limit (u : I → ℤ) :
    Tendsto (fun k => bit (harmonic k u = 1)) atTop (𝓝 (bit (u=0))) :=
  tendsto_const_nhds.congr' ((harmonic_event u).mono fun k hk => by simp [hk])

theorem spectrum_limit (w : A → ℝ) (D : A → I → ℤ) (m : A → ℤ) (a : A) :
    Tendsto (fun k => spectrum w D m k a) atTop
      (𝓝 (w a * bit (D a = 0) * (m a:ℝ)^2)) :=
  ((scope_limit (D a)).const_mul _).mul (chord_limit _)

theorem spectrum_nn (h : Weight w) (D : A → I → ℤ) (m : A → ℤ) (k : ℕ) (a : A) :
    0 ≤ spectrum w D m k a :=
  mul_nonneg (mul_nonneg (h.nn _) (bit_nn _)) (chord_nn ..)

end Clock.Dyson

end Phase
end Ohmic
