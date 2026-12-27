module

public import Ohmic.FormSupport
public import Ohmic.FormWindow
public import Ohmic.Contact

/-! Contact on both sides of the binding threshold for every closed-system near-minimizer. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Friedrichs

open Classical

open Net Laplace

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable {J : V → V → ℝ} {p u t ε δ z n E D : ℝ}

theorem contact_tilt [Nonempty V] (h : Lattice J z) (hp : 1 < p) (ht : 0 < t)
    (hz : 0 ≤ z) (hn : 0 < n) (hv : (n,E,D) ∈ closedData (pairNet J) p t (u*A p t))
    (he : E < ((pairNet J).bottom p t (u*A p t) + δ * A p t) * n) :
    binding J p t (u*A p t) / A p t - binding J p t ((2*z)*A p t) / A p t <
      δ + (2*z-u) * (D/n) := by
  have ha := A_pos hp ht
  have hb := change_cost h.pair_regular ht.le (show 0 ≤ 2*z*A p t by positivity) hv
  rw [binding,binding,← sub_div,div_lt_iff₀ ha,← mul_div_assoc]
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_right_comm _ (A p t) n,add_mul δ _ n,div_mul_cancel₀ _ hn.ne']
  linarith only [he,hb]

theorem threshold_slope {s a b x : ℝ} (hs : s ≠ 0)
    (hd : 4*δ = |s| * ε) (ha : |a - max s 0| < δ) (hb : |b| < δ)
    (hx : 0 ≤ x) (hy : x ≤ 1) (h : a - b < δ + s*x) :
    (if 0 < s then 1-ε else 0) ≤ x ∧ x ≤ (if 0 < s then 1 else ε) := by
  have h₁ := (abs_lt.mp ha).1
  have h₂ := (abs_lt.mp hb).2
  rcases hs.lt_or_gt with hneg|hpos
  · rw [abs_of_neg hneg] at hd
    rw [max_eq_right hneg.le] at h₁
    rw [ite_eq_right hneg.not_gt,ite_eq_right hneg.not_gt]
    refine ⟨hx,le_of_mul_le_mul_left ?_ (neg_pos.mpr hneg)⟩
    linarith only [h₁,h₂,hd,h,hb,abs_nonneg b]
  rw [abs_of_pos hpos] at hd
  rw [max_eq_left hpos.le] at h₁
  rw [ite_eq_left hpos,ite_eq_left hpos]
  refine ⟨le_of_mul_le_mul_left ?_ hpos,hy⟩
  linarith only [h₁,h₂,hd,h,hb,abs_nonneg b]

end Ohmic.Fock.Friedrichs
