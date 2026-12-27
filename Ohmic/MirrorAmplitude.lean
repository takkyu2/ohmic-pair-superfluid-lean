module

public import Ohmic.SliceTrace

/-! Limit of each complex entry before either species is summed. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} [Fintype V] {M k n : ℕ} (D E : Data V M)

def phased (N : ℕ) (x : Line V M) : ℂ :=
  (single N D.β D.t D.U x : ℂ) * Complex.exp (↑(Slice.phase D x) * Complex.I)

theorem entry_limit {x : Line V M} (h : regular x) (N : ℕ) (hn : number x = N) :
    Tendsto (fun n => entryWeight D (n+1) x.1.start x.1.start (tape x (n+1))) atTop
      (𝓝 (phased D N x)) := by
  by_cases hx : legal x
  · have hl := ((energy_limit D h).const_mul D.β).neg.rexp.mul_const (hops D x)
    have he := (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).mul_const
      (Complex.exp (↑(Slice.phase D x) * Complex.I))
    rw [phased,single,ite_eq_left ⟨hx,hn⟩]
    refine he.congr' ?_
    filter_upwards [sorted_ev h] with n ho
    exact ((eval_complex D h ho).trans (ite_eq_left hx)).symm
  rw [phased,single,ite_eq_right (not_and_of_not_left _ hx),Complex.ofReal_zero,zero_mul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [sorted_ev h] with n ho
  exact ((eval_complex D h ho).trans (ite_eq_right hx)).symm

theorem phased_off (N : ℕ) (x : Line V M) (h : number x ≠ N) :
    phased D N x = 0 := by simp [phased,single,h]

theorem re_phased (N : ℕ) (x : Line V M) :
    (phased D N x).re = Real.cos (Slice.phase D x) * single N D.β D.t D.U x := by
  rw [phased,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re,mul_comm]

theorem im_phased (N : ℕ) (x : Line V M) :
    (phased D N x).im = Real.sin (Slice.phase D x) * single N D.β D.t D.U x := by
  rw [phased,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im,mul_comm]

end Ohmic.Mirror
