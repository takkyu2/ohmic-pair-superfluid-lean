module

public import Ohmic.Scalars
public import Ohmic.BoseMix
public import Ohmic.StartLabel
public import Ohmic.Measurements

/-! Physical occupation differences, continuum Ohmic density and the pre-relaxation on-site cost. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory
variable {k : ℕ} {m : Matter}

def action (m : Matter) (u : Fin k → ℝ) (N : Counts k) :=
  (∫ p, (difference N (older u p.1) - difference N (older u p.2))^2
    ∂Bath.mix 1 (Bath.ohmic m.alpha m.w)) / 2

theorem prefixBM (u : Fin k → ℝ) (F : Finset (Fin k) → ℝ) :
    BM (fun t => F (older u t)) := by
  let g (t : ℝ) (i : Fin k) : Bool := if u i < t then true else false
  have hm : Measurable g := by
    refine Measurable.of_eval fun i => ?_
    exact Measurable.ite (measurableSet_lt (measurable_const (a:=u i)) measurable_id)
      measurable_const measurable_const
  let f (b : Fin k → Bool) := F (univ.filter fun i => b i)
  have h := (BM.finite f).comp hm
  simpa [f,g,older] using h

theorem action_eq (hm : m.Proper) (u : Fin k → ℝ) (N : Counts k) :
    action m u N = retarded m.w m.C u (difference N) := by
  have h := prefixBM u (difference N)
  have hb : BM (fun p : ℝ × ℝ => (difference N (older u p.1) -
      difference N (older u p.2))^2) :=
    ((h.comp measurable_fst).sub (h.comp measurable_snd)).pow 2
  rw [action,physical_mix hm hb,retarded]
  ring

theorem action_start (hm : m.Proper) (u : Fin k → ℝ) (Z : Counts k) (i : Minima) :
    action m u (fromStart Z i) = retarded m.w m.C u (difference Z) := by
  have he (S T : Finset (Fin k)) :
      difference (fromStart Z i) S - difference (fromStart Z i) T =
        difference Z S - difference Z T := by
    simp only [difference,fromStart,Int.cast_sub,Int.cast_add]
    ring
  simp only [action,he]
  exact action_eq hm u Z

def bareSite (m : Matter) (i j : ℝ) :=
  m.d.shape i j + (2*m.alpha*m.w)*(i-j)^2

theorem bare_cross (m : Matter) (i j : ℝ) :
    bareSite m (i+1) (j+1) + bareSite m i j - bareSite m (i+1) j - bareSite m i (j+1) =
      m.d.U - 4*m.alpha*m.w := by
  unfold bareSite Well.shape
  ring

theorem static (m : Matter) (u : Fin k → ℝ) (i : Minima) :
    action m u (fromStart 0 i) = 0 := by simp [action,difference,fromStart]

end Micro

end Clock.Dyson

end Phase
end Ohmic
