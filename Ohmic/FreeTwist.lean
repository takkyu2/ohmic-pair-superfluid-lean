module

public import Ohmic.Twice

/-! Free energy for a seam phase. The helicity modulus is its curvature in the total twist at zero. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {Y : Type} {w X : Y → ℝ}

theorem log_curvature (hw : Weight w) (hz : 0 < ∑' a, w a)
    (h₁ : Summable (fun a => w a * X a)) (h₂ : Summable (fun a => w a * (X a)^2)) :
    let F := fun t => -Real.log (cosine w X t)
    (∀ᶠ t in 𝓝 0, 0 < cosine w X t) ∧ HasDerivAt F 0 0 ∧
      HasDerivAt (deriv F) ((∑' a, w a * (X a)^2) / ∑' a, w a) 0 := by
  have h := sector_deriv hw h₁ 0
  rw [zero_velocity] at h
  have hx : 0 < cosine w X 0 := (zero_cosine w X).symm ▸ hz
  have hf := h.continuousAt.eventually (lt_mem_nhds hx)
  refine ⟨hf,by simpa using! (h.log hx.ne').neg,?_⟩
  have he : (deriv fun t => -Real.log (cosine w X t)) =ᶠ[𝓝 0]
      (fun t => -(velocity w X t / cosine w X t)) :=
    hf.mono fun t ht => ((sector_deriv hw h₁ t).log (ne_of_gt ht)).neg.deriv
  have hh := ((velocity_deriv h₂).div h hx.ne').neg
  have hn : (∑' a, w a) ≠ 0 := hz.ne'
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hh using 1
  rw [zero_cosine,zero_velocity]
  field_simp
  ring

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def locked (m : Matter) (a : Events E) := p H A m a * bit (D A a = 0)

def fieldZ (m : Matter) (s : Bool) (a : E → ℤ) :=
  cosine (locked H A m) (fun l => W s a (j l))

def free (m : Matter) (s : Bool) (a : E → ℤ) (t : ℝ) :=
  -Real.log (fieldZ H A m s a t)

theorem locked_weight (hm : m.Proper) : Weight (locked H A m) :=
  (p_weight H A hm).mask _

theorem locked_sum (hm : m.Proper) {f : Current E → ℝ} (hf : observable f) :
    Summable (fun l => locked H A m l * f (j l)) := by
  simpa only [locked,D,mul_assoc,closed] using (hf.closed_test A).sum H A hm

theorem free_seam (hm : m.Proper) (s : Bool) (a : E → ℤ) :
    fieldZ H A m s a 0 = Z H A m ∧ (∀ᶠ t in 𝓝 0, 0 < fieldZ H A m s a t) ∧
      HasDerivAt (free H A m s a) 0 0 ∧
      HasDerivAt (deriv (free H A m s a)) (msq H A m s a) 0 := by
  refine ⟨zero_cosine ..,?_⟩
  have he := log_curvature (locked_weight H A hm) (Z_pos H A hm)
    (locked_sum H A hm (W_test s a)) (locked_sum H A hm (W_test s a).sq)
  have hh : msq H A m s a =
      (∑' l, locked H A m l * W s a (j l)^2) / ∑' l, locked H A m l := by
    simp only [msq,expect,thermal,closed,locked,D,Z,closedMass,mul_assoc]
  rw [hh]
  exact he

theorem stiffness_curvature (hm : m.Proper) (n : ℕ) (s : Bool) (a : E → ℤ) :
    stiffness H A m n s a =
      (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * deriv (deriv (free H A m s a)) 0 := by
  rw [(free_seam H A hm s a).2.2.2.deriv,stiffness]

end Clock.Dyson

end Phase
end Ohmic
