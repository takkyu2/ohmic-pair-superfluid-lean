module

public import Ohmic.LevelTriangle

/-! Splitting the periodic heat kernel into a time-ordered and a separable term. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Level

open Classical

open Real Bath

variable {a : ℝ} {r : ℝ → ℝ}

def earlier (a : ℝ) (r : ℝ → ℝ) (s : ℝ) := heat a s * r s
def later (a : ℝ) (r : ℝ → ℝ) (s : ℝ) := exp (a*s) * r s
def link (f g : ℝ → ℝ) (p : ℝ × ℝ) := f p.1*g p.2
def sym (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := F p + F p.swap

theorem earlier_int (a : ℝ) (hr : BM r) : Integrable (earlier a r) unitTime :=
  time_int ((interval hr).continuousOn_mul (heat_cont a).continuousOn)

theorem later_int (a : ℝ) (hr : BM r) : Integrable (later a r) unitTime :=
  time_int ((interval hr).continuousOn_mul (by fun_prop))

theorem link_int {f g : ℝ → ℝ} (hf : Integrable f unitTime) (hg : Integrable g unitTime) :
    Integrable (link f g) times := hf.mul_prod hg

theorem sym_int {F : ℝ × ℝ → ℝ} (hF : Integrable F times) : Integrable (sym F) times :=
  hF.add hF.swap

theorem sym_value {F : ℝ × ℝ → ℝ} (hF : Integrable F times) :
    (∫ p, sym F p ∂times) = 2 * ∫ p, F p ∂times := by
  unfold sym
  have hg : Integrable (fun p => F p.swap) times := hF.swap
  rw [integral_add hF hg]
  unfold times
  rw [integral_prod_swap F,two_mul]

theorem profile_ordered (a : ℝ) (r : ℝ → ℝ) {s t : ℝ} (h : t < s) :
    Bath.wave a |s-t| * (r s * r t) =
    (1-heat a 1)*sym (triangle (earlier a r) (later a r)) (s,t) +
    heat a 1*sym (link (earlier a r) (later a r)) (s,t) := by
  have h1 : exp (-a * (s-t)) = heat a s * exp (a*t) := by
    rw [heat,← exp_add]; congr 1;ring
  have h2 : exp (-a * (1-(s-t))) = heat a 1 * (heat a t * exp (a*s)) := by
    rw [heat,heat,← exp_add,← exp_add]; congr 1;ring
  simp only [Bath.wave,abs_of_pos (sub_pos.mpr h),h1,h2,sym,triangle,link,earlier,later,
    Prod.swap_prod_mk, ite_eq_left h,ite_eq_right h.asymm]
  ring

theorem profile_eq (a : ℝ) (r : ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 ≠ p.2) :
    Bath.wave a |p.1-p.2| * (r p.1 * r p.2) =
    (1-heat a 1)*sym (triangle (earlier a r) (later a r)) p +
    heat a 1*sym (link (earlier a r) (later a r)) p := by
  rcases lt_or_gt_of_ne hp with h|h
  · have hs (F : ℝ × ℝ → ℝ) : sym F p = sym F p.swap := by simp [sym,add_comm]
    rw [hs,hs (link _ _),abs_sub_comm,mul_comm (r p.1)]
    exact profile_ordered a r h
  exact profile_ordered a r h

end Ohmic.Level
