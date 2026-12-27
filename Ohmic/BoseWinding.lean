module

public import Ohmic.BoseCorrelation
public import Ohmic.Peierls

/-! Winding observables computed with the unscaled, closed hopping weights. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def meanValue (m : Matter) (F : Current E → ℝ) :=
  (∑' l, term H A m 0 l * F (j l)) / mass H A m 0

def variance (m : Matter) (s : Bool) (a : E → ℤ) :=
  meanValue H A m (fun z => (W s a z)^2)

def prob (m : Matter) (s : Bool) (a : E → ℤ) :=
  meanValue H A m (fun z => bit (wind s a z ≠ 0))

def modulus (m : Matter) (n : ℕ) (s : Bool) (a : E → ℤ) :=
  (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * variance H A m s a

def realZ (m : Matter) (s : Bool) (a : E → ℤ) :=
  cosine (term H A m 0) (fun l => W s a (j l))

def energy (m : Matter) (s : Bool) (a : E → ℤ) (t : ℝ) :=
  -Real.log (realZ H A m s a t)

def peierlsTerm (m : Matter) (s : Bool) (a : E → ℤ) (t : ℝ) (l : Events E) :=
  (term H A m 0 l:ℂ) * peierls s a t l.2

theorem closed_eq (hw : Wires H A) (hm : m.Proper) (l : Events E) :
    term H A m 0 l = normal V m * locked H A m l := by
  rw [term_eq H A hw hm zero_source,add_zero,locked]

theorem mean_eq (hw : Wires H A) (hm : m.Proper) (F : Current E → ℝ) :
    meanValue H A m F = expect H A m F := by
  rw [meanValue,partition H A hw hm]
  simp only [closed_eq H A hw hm,mul_assoc,tsum_mul_left,
    mul_div_mul_left _ _ (normal_pos hm).ne',locked,D,expect,thermal,closed]

theorem modulus_eq (hw : Wires H A) (hm : m.Proper) (n : ℕ) (s : Bool) (a : E → ℤ) :
    modulus H A m n s a = stiffness H A m n s a := by
  rw [modulus,stiffness,variance,msq,mean_eq H A hw hm]

theorem moments_sum (hw : Wires H A) (hm : m.Proper) {F : Current E → ℝ} (hF : observable F) :
    Summable (fun l => term H A m 0 l * F (j l)) := by
  simp only [closed_eq H A hw hm,mul_assoc]
  exact (locked_sum H A hm hF).mul_left _

theorem peierls_sum (hw : Wires H A) (hm : m.Proper) (s : Bool) (a : E → ℤ) (t : ℝ) :
    HasSum (peierlsTerm H A m s a t) (realZ H A m s a t:ℂ) := by
  have he : realZ H A m s a t = normal V m * fieldZ H A m s a t := by
    simp only [realZ,fieldZ,cosine,closed_eq H A hw hm,mul_assoc,tsum_mul_left]
  rw [he,Complex.ofReal_mul,← peierls_trace H A hm]
  have h := (peierls_summable H A hm s a t).hasSum.mul_left (normal V m:ℂ)
  refine h.congr_fun fun l => ?_
  rw [peierlsTerm,closed_eq H A hw hm,Complex.ofReal_mul,mul_assoc]

end Micro

end Clock.Dyson

end Phase
end Ohmic
