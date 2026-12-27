module

public import Ohmic.Subdivide

/-! Uniform real spin bound by a dyadic decomposition from a single site to half the period. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Cube

variable {n m : ℕ} {X : Type} [AddCommGroup X] [Fintype X]
    (s : Scale) (χ : Ch X) (a : ℂ)

theorem three_moves (ha : ‖a‖=1) (hp : 0 < m) (hm : m ≤ side n)
    (p : Vertex n) {u v w : ℕ}
    (hu : u ≤ side n) (hv : v ≤ side n) (hw : w ≤ side n) :
    Control (density s χ) (((u:ℝ) + v + w) * 3 * slack / (m:ℝ)^2)
      (box χ a m p) (box χ a m (move p u v w)) := by
  have h₁ := (bound s χ a ha hp hm p hu).symm
  have h₂ := (crosswise s χ a ha hp hm (shift u p) hv false).symm
  have h₃ := (crosswise s χ a ha hp hm (turn false (shift v (turn false (shift u p)))) hw true).symm
  convert Control.three (fun θ => (positive s χ θ).le) h₁ h₂ h₃ using 1
  · ring
  · rfl

theorem grow (ha : ‖a‖=1) (hp : 0 < m) (hm : m ≤ side n) (p : Vertex n) :
    Control (density s χ) (9*slack/m) (box χ a m p) (box χ a (m+m) p) := by
  have he (b : Bool) : jump m b ≤ m := by cases b <;> simp [jump]
  have hh (b : Triple Bool) :
      Control (density s χ) (9*slack/m) (box χ a m p) (box χ a m (corner p m b)) := by
    refine (three_moves s χ a ha hp hm p ((he b.1).trans hm)
      ((he b.2.1).trans hm) ((he b.2.2).trans hm)).mono
        (fun θ => (positive s χ θ).le) ?_
    have hw : (↑(jump m b.1) + ↑(jump m b.2.1) + ↑(jump m b.2.2):ℝ) ≤ ↑m+↑m+↑m :=
      by exact_mod_cast Nat.add_le_add (Nat.add_le_add (he b.1) (he b.2.1)) (he b.2.2)
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hp
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hw slack_pos.le]
  simpa only [mean_const,← divide] using
    Control.average (u := fun _ : Triple Bool => box χ a m p)
      (v := fun b => box χ a m (corner p m b)) (fun θ => (positive s χ θ).le) hh

theorem chain {m : ℕ} (ha : ‖a‖=1) (hp : 0 < m) (hm : m ≤ side n) (p q : Vertex n) :
    Control (density s χ) (500*slack/m) (box χ a m p) (box χ a m q) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hp
  have hn (θ : Vertex n → X) := (positive s χ θ).le
  by_cases h : m+m ≤ side n
  · refine (Control.middle hn (grow s χ a ha hp hm p)
      (chain (m:=m+m) ha (by omega) h p q) (grow s χ a ha hp hm q).symm).mono hn ?_
    rw [Nat.cast_add]
    field_simp
    linarith [slack_pos]
  let u := (q.1-p.1).val
  let v := (q.2.1-p.2.1).val
  let w := (q.2.2-p.2.2).val
  have hu : u < side n := ZMod.val_lt _
  have hv : v < side n := ZMod.val_lt _
  have hw : w < side n := ZMod.val_lt _
  have he : move p u v w = q := by
    simp [move,u,v,w]
  have hh := three_moves s χ a ha hp hm p hu.le hv.le hw.le
  rw [he] at hh
  refine hh.mono hn ?_
  have hx : (↑u + ↑v + ↑w:ℝ) ≤ 6*↑m := by exact_mod_cast (show u+v+w ≤ 6*m by omega)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hx slack_pos.le, mul_pos hm' slack_pos]
termination_by side n - m

omit [Fintype X] in
theorem singleton (p : Vertex n) (θ : Vertex n → X) :
    box χ a 1 p θ = Slice.spin χ a (θ p) := by
  simp [box,mean,spot,scatter]

theorem component (ha : ‖a‖=1) (p q : Vertex n) :
    Control (density s χ) (500*slack) (fun θ => Slice.spin χ a (θ p))
      (fun θ => Slice.spin χ a (θ q)) := by
  simpa only [Control,singleton,Nat.cast_one,div_one] using
    chain s χ a ha (m:=1) (by decide) (by unfold side; omega) p q

end Cube

end Phase
end Ohmic
