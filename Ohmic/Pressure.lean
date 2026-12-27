module

public import Ohmic.Overlay

/-! Strict positivity at all real twists and a two-to-one bound for switching one site. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {E V Ω : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {b n K : ℕ} {ε J T w r c : ℝ}
    {d : Device Ω b n} {H : E → Finset V} {A : E → V → ℤ}
    {t : Time (bins b) n → ℝ} {R Q : V → (E → Ω) → ℝ} {p : E → Ω → ℂ}

theorem Calibrated.sparse (h : Calibrated d J T w r t K) (hw : Wires H A)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : Allowed d H A w t ε R)
    (hp : NormalAt p d.g) (hpu : ∀ e z, ‖p e z‖ ≤ c * d.p z) (hb : 1 ≤ c)
    (hl : c^6 * r ≤ ε * LocalSum.budget) :
    LocalSum.Sparse (near H) (activity H d.g p R) :=
  ref_sparse hw.ends hw.degree hp hq.reads fun S => limit_activity hw.ends hw.degree hq.reads
    hp hpu h.nn h.charged h.gn he hb h.rate.le hl (h.joint hw he he' hq S)

def adjusted (p : E → Ω → ℂ) (m : E → ℝ) (e : E) (z : Ω) := p e z / m e

def pressure (p : E → Ω → ℂ) (R : V → (E → Ω) → ℝ) :=
  (moment p (liftSite R) univ).re

structure Tilt (d : Device Ω b n) (p : E → Ω → ℂ) (m : E → ℝ) (rev : Ω ≃ Ω) (c : ℝ) : Prop where
  paid : ∀ e, ∑ z, p e z * (d.g z : ℂ)^2 = (m e : ℂ)
  pos : ∀ e, 0 < m e
  size : ∀ e z, ‖p e z‖ ≤ c * d.p z * m e
  symm : ∀ e z, p e (rev z) = star (p e z)
  even : ∀ z, d.g (rev z) = d.g z
  one : 1 ≤ c

variable {m : E → ℝ} {rev : Ω ≃ Ω}

omit [Fintype E] [DecidableEq E] [Nonempty Ω] in
theorem Tilt.normed (hp : Tilt d p m rev c) : NormalAt (adjusted p m) d.g := by
  intro e
  have he : (m e : ℂ) ≠ 0 := by exact_mod_cast (hp.pos e).ne'
  simp only [adjusted,div_mul_eq_mul_div,← sum_div,hp.paid,div_self he]

omit [Fintype E] [DecidableEq E] [Nonempty Ω] in
theorem Tilt.le (hp : Tilt d p m rev c) (e : E) (z : Ω) :
    ‖adjusted p m e z‖ ≤ c * d.p z := by
  rw [adjusted,norm_div,Complex.norm_real,Real.norm_of_nonneg (hp.pos e).le]
  exact (div_le_iff₀ (hp.pos e)).mpr (hp.size _ _)

omit [Nonempty Ω] in
theorem Tilt.real (hp : Tilt d p m rev c) (H : E → Finset V)
    (hr : ∀ i x, R i (rev ∘ x) = R i x) :
    LocalSum.RealOn (activity H d.g (adjusted p m) R) :=
  ref_real H rev (fun e z => by simp [adjusted,hp.symm]) hp.even hr

omit [DecidableEq V] [Nonempty Ω] in
theorem Tilt.restore (hp : Tilt d p m rev c) (R : V → (E → Ω) → ℝ) :
    pressure p R = pressure (adjusted p m) R * ∏ e, m e := by
  let a := (∏ e, m e)
  have ha : (a:ℂ) ≠ 0 := by
    have h : 0 < a := prod_pos fun _ _ => hp.pos _
    exact_mod_cast h.ne'
  have he (x : E → Ω) : Tensor.weight (adjusted p m) x = Tensor.weight p x / a := by
    simp only [Tensor.weight,adjusted,prod_div_distrib,a,Complex.ofReal_prod]
  have hh : moment (adjusted p m) (liftSite R) univ * a = moment p (liftSite R) univ := by
    simp only [moment,eval,he,div_mul_eq_mul_div,← sum_div,div_mul_cancel₀ _ ha]
  rw [pressure,← hh,Complex.mul_re]
  simp only [pressure,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem Calibrated.positive (h : Calibrated d J T w r t K) (hw : Wires H A)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : Allowed d H A w t ε R)
    (hp : Tilt d p m rev c) (hl : c^6 * r ≤ ε * LocalSum.budget)
    (hr : ∀ i x, R i (rev ∘ x) = R i x) :
    0 < pressure p R := by
  rw [hp.restore,pressure,← ref_expand H d.g]
  exact mul_pos (LocalSum.positive (h.sparse hw he he' hq hp.normed hp.le hp.one hl)
    (hp.real H hr) _) (prod_pos fun _ _ => hp.pos _)

theorem Calibrated.compare (h : Calibrated d J T w r t K) (hw : Wires H A)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : Allowed d H A w t ε R)
    (hq' : Allowed d H A w t ε Q) (hp : Tilt d p m rev c) (hl : c^6 * r ≤ ε * LocalSum.budget)
    (hr : ∀ i x, R i (rev ∘ x) = R i x) (hr' : ∀ i x, Q i (rev ∘ x) = Q i x)
    {v : V} (heq : ∀ i, i ≠ v → R i = Q i) :
    pressure p R ≤ 2 * pressure p Q := by
  rw [hp.restore,hp.restore Q,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => (hp.pos _).le)
  rw [pressure,pressure,← ref_expand H d.g,← ref_expand H d.g]
  refine LocalSum.ratio (x:=v) (h.sparse hw he he' hq hp.normed hp.le hp.one hl) (hp.real H hr)
    (h.sparse hw he he' hq' hp.normed hp.le hp.one hl) (hp.real H hr') ?_ _
  intro S hs
  have hh : selectSite (ref H d.g) (variation H d.g R) S =
      selectSite (ref H d.g) (variation H d.g Q) S := by
    funext i x
    by_cases hi : i ∈ S
    · simp [selectSite,variation,liftSite,hi,heq i (fun h' => hs (h' ▸ hi))]
    simp [selectSite,hi]
  simp only [activity,block,hh]

end Clock

end Phase
end Ohmic
