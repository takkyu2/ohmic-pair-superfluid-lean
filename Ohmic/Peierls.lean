module

public import Ohmic.FreeTwist

/-! The Peierls factors are inserted on the individual single-particle hops. Time reversal cancels the sine part. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter} {k : ℕ}

def phaseStep (s : Bool) (v : Mark) : ℤ := hop true v + orient s * hop false v

def peierls (s : Bool) (a : E → ℤ) (t : ℝ) (l : Listing E k) :=
  ∏ i, Complex.exp ((t:ℂ) * ((phaseStep s (l i).2 * a (indexOf l i) : ℤ):ℂ) * Complex.I)

theorem phaseStep_unit (s : Bool) (v : Mark) : |phaseStep s v| = 1 := by
  rcases v with ⟨_|_,_|_⟩ <;> cases s <;> decide

theorem wind_sum (s : Bool) (a : E → ℤ) (l : Listing E k) :
    wind s a (current l) = ∑ i, phaseStep s (l i).2 * a (indexOf l i) := by
  simp only [wind,tally,axial,channel,current,mul_sum,← sum_add_distrib,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (indexOf l i)]
  · simp [phaseStep]
  · intro e _ he
    simp [Ne.symm he]
  simp

theorem peierls_eq (s : Bool) (a : E → ℤ) (t : ℝ) (l : Listing E k) :
    peierls s a t l = Complex.exp ((↑(t * W s a (current l)):ℂ) * Complex.I) := by
  rw [peierls,← Complex.exp_sum,W,wind_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,Int.cast_sum,mul_sum,sum_mul]

def twistedSum (m : Matter) (s : Bool) (a : E → ℤ) (t : ℝ) :=
  ∑' l : Events E, (locked H A m l:ℂ) * peierls s a t l.2

theorem peierls_summable (hm : m.Proper) (s : Bool) (a : E → ℤ) (t : ℝ) :
    Summable (fun l : Events E => (locked H A m l:ℂ) * peierls s a t l.2) := by
  have hw := locked_weight H A hm
  refine .of_norm_bounded hw.sum fun l => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.nn _),peierls_eq,
    Complex.norm_exp]
  simp

omit [DecidableEq E] in
theorem W_negative (s : Bool) (a : E → ℤ) (z : Current E) :
    W s a (-z) = -W s a z := by
  have he (e) : axial s (-z) e = -axial s z e := by
    simp only [axial,channel,Pi.neg_apply]
    ring
  simp only [W,wind,tally,he,neg_mul,sum_neg_distrib,Int.cast_neg]

theorem no_sine (hm : m.Proper) (s : Bool) (a : E → ℤ) (t : ℝ) :
    ∑' l, locked H A m l * Real.sin (t * W s a (j l)) = 0 := by
  let f (z) := bit (balance A z = 0) * Real.sin (t * W s a z)
  have h := thermal_neg H A hm f fun z => by
    rw [abs_mul,abs_of_nonneg (bit_nn _)]
    exact (mul_le_of_le_one_right (bit_nn _) (Real.abs_sin_le_one _)).trans (bit_le _)
  have he (z) : f (-z) = -f z := by
    simp only [f,balance_neg,neg_eq_zero,W_negative,mul_neg,Real.sin_neg]
  simp only [he,thermal,mul_neg,tsum_neg] at h
  simpa only [locked,D,mul_assoc,f] using neg_eq_self.mp h

theorem peierls_trace (hm : m.Proper) (s : Bool) (a : E → ℤ) (t : ℝ) :
    twistedSum H A m s a t = (fieldZ H A m s a t:ℂ) := by
  have hs := peierls_summable H A hm s a t
  apply Complex.ext
  · rw [twistedSum,Complex.re_tsum hs,Complex.ofReal_re]
    simp [fieldZ,cosine,peierls_eq,Complex.exp_re,j]
  rw [twistedSum,Complex.im_tsum hs,Complex.ofReal_im]
  simpa [peierls_eq,Complex.exp_im,j] using no_sine H A hm s a t

end Clock.Dyson

end Phase
end Ohmic
