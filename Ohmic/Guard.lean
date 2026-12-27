module

public import Ohmic.Normalize

/-! A disk criterion controlling one-edge quotients of complex partition functions independently of volume. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {E V Ω : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Fintype Ω] {H : E → Finset V} {A : E → V → ℤ} {p q : E → Ω → ℂ}
    {Q : V → (E → Ω) → ℝ} {b n K : ℕ} {d : Device Ω b n}
    {J T w r ε : ℝ} {t : Time (bins b) n → ℝ}

structure Guard (d : Device Ω b n) (p : E → Ω → ℂ) : Prop where
  bound : ∀ e z, ‖p e z‖ ≤ d.p z
  away : ∀ e, 1/4 ≤ ‖edgeMass d.g p e‖

omit [Fintype E] [DecidableEq E] in
theorem Guard.nonzero (h : Guard d p) (e : E) : edgeMass d.g p e ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h.away e))

omit [Fintype E] [DecidableEq E] in
theorem Guard.factor (h : Guard d p) (e : E) (z : Ω) :
    ‖normalizedEdge d.g p e z‖ ≤ 4*d.p z := by
  rw [normalizedEdge,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero e)),mul_comm,
    ← mul_assoc]
  exact (h.bound e z).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (h.bound e z))
    (by linarith [h.away e]))

theorem envelope_bound (hd : Calibrated d J T w r t K) : normalizer d.p d.g ≤ envelope T := by
  refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hd.nn z)) hd.root
  have hh : d.cap z ≤ 1 := (hd.cap_le z).trans (absorb_le (by positivity) _)
  have hn := hd.gn z
  have hl := hd.g_le z
  refine le_trans (show d.g z ^ 2 ≤ d.cap z by nlinarith) ?_
  have hp := hn.trans hl
  nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (d.cap z)]

omit [Fintype E] [DecidableEq E] in
theorem Guard.upper (h : Guard d p) (hd : Calibrated d J T w r t K) (e : E) :
    ‖edgeMass d.g p e‖ ≤ envelope T := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (envelope_bound hd))
  intro z _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hd.gn z)]
  exact mul_le_mul_of_nonneg_right (h.bound _ _) (sq_nonneg _)

variable [Nonempty Ω]

structure Cluster (d : Device Ω b n) (H : E → Finset V) (A : E → V → ℤ)
    (Q : V → (E → Ω) → ℝ) (J T w r ε : ℝ) (t : Time (bins b) n → ℝ) (K : ℕ) : Prop where
  graph : Wires H A
  temp : Calibrated d J T w r t K
  pos : 0 < ε
  small : ε ≤ 1
  fits : 4^6 * r ≤ ε * LocalSum.budget
  allowed : Allowed d H A w t ε Q

variable (h : Cluster d H A Q J T w r ε t K)
include h

theorem Cluster.sparse (hp : Guard d p) :
    LocalSum.Sparse (near H) (activity H d.g (normalizedEdge d.g p) Q) :=
  h.temp.sparse h.graph h.pos h.small h.allowed (centered hp.nonzero)
    hp.factor (by norm_num) h.fits

theorem Cluster.nonzero (hp : Guard d p) : full p Q ≠ 0 := by
  rw [restore_product H Q hp.nonzero]
  exact mul_ne_zero (no_zero (h.sparse hp) _) (prod_ne_zero_iff.mpr fun e _ => hp.nonzero e)

theorem Cluster.ratio (hp : Guard d p) (hq : Guard d q)
    {e : E} (he : ∀ i, i ≠ e → p i = q i) :
    ‖full p Q‖ ≤ 64 * envelope T * ‖full q Q‖ := by
  have hz := complex_ratio (h.sparse hp) (h.sparse hq) (H e) univ
    (outside_edge he hp.nonzero hq.nonzero h.graph.ends h.allowed.reads)
  have hm := prod_ratio d.g he (B:=4 * envelope T)
    ((hp.upper h.temp e).trans (by
      nlinarith [mul_le_mul_of_nonneg_left (hq.away e) (show 0 ≤ envelope T from (Real.exp_pos _).le)]))
  rw [restore_product H Q hp.nonzero,restore_product H Q hq.nonzero,norm_mul,norm_mul]
  rw [h.graph.ends] at hz
  exact (mul_le_mul hz hm (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Clock.Dyson

end Phase
end Ohmic
