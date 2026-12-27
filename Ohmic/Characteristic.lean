module

public import Ohmic.Parity

/-! Real current transform, complex character expansion, and the fixed-mesh limit. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V X : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def phase (ξ ζ : E → Ch X) (z : Current E) :=
  ∏ e, (ξ e)^(z e true) * (ζ e)^(z e false)

def characteristic (m : Matter) (ξ ζ : E → Ch X) (x : X) :=
  thermal H A m (fun z => cs (phase ξ ζ z) x)

omit [DecidableEq E] [Fintype X] in
theorem phase_neg (ξ ζ : E → Ch X) (z : Current E) :
    phase ξ ζ (-z) = (phase ξ ζ z)⁻¹ := by
  simp only [phase,Pi.neg_apply,zpow_neg,mul_inv,prod_mul_distrib,prod_inv_distrib]

omit [Fintype X] in
theorem angle_eq (m : Matter) (n : ℕ) (ξ ζ : E → Ch X) (x : X) :
    m.angle H A n ξ ζ x = finiteSum H A m n (fun z => cs (phase ξ ζ z) x) := by
  rw [m.angle_sum]
  rfl

theorem angle_converges (hm : m.Proper) (ξ ζ : E → Ch X) (x : X) :
    Tendsto (fun n => m.angle H A (n+1) ξ ζ x) atTop (𝓝 (characteristic H A m ξ ζ x)) := by
  simp only [angle_eq]
  exact clock_limit H A hm (.bounded zero_le_one (fun _ => cs_abs _ _))

theorem imaginary (hm : m.Proper) (ξ ζ : E → Ch X) (x : X) :
    thermal H A m (fun z => (phase ξ ζ z x).im) = 0 := by
  have he := thermal_neg H A hm (fun z => (phase ξ ζ z x).im)
    (fun z => (Complex.abs_im_le_norm _).trans_eq (AddChar.norm_apply _ _))
  simp only [thermal,phase_neg,AddChar.inv_apply,AddChar.map_neg_eq_conj,Complex.conj_im,
    mul_neg,tsum_neg] at he
  exact neg_eq_self.mp he

theorem characteristic_expansion (hm : m.Proper) (ξ ζ : E → Ch X) :
    Expansion (characteristic H A m ξ ζ) (p H A m) (fun a => phase ξ ζ (j a)) := by
  intro x
  have hs := char_total (p_weight H A hm) (fun a => phase ξ ζ (j a)) x
  convert hs.hasSum using 1
  apply Complex.ext
  · rw [Complex.re_tsum hs]
    simp [characteristic,thermal,cs]
  rw [Complex.im_tsum hs]
  simpa [thermal] using (imaginary H A hm ξ ζ x).symm

end Clock.Dyson

end Phase
end Ohmic
