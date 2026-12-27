module

public import Ohmic.Device

/-! A common exponential activity bound, uniform in all good-site labels. -/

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

variable {V E Ω : Type} [Fintype E] [DecidableEq V] {b n K : ℕ} {ε J T w r : ℝ}
    {d : Device Ω b n} {H : E → Finset V} {A : E → V → ℤ}
    {t : Time (bins b) n → ℝ} {Q R : V → (E → Ω) → ℝ}

/-- Site factors before extracting the lower label. -/
structure Bracket (d : Device Ω b n) (H : E → Finset V) (A : E → V → ℤ) (w : ℝ)
    (t : Time (bins b) n → ℝ) (Q : V → (E → Ω) → ℝ) : Prop where
  reads : ∀ i, Uses (Thin.incident H i) (Q i)
  low : ∀ i x, d.lower H i x ≤ Q i x
  high : ∀ i x, Q i x ≤ bath A w (strong b) t i (d.read ∘ x)

/-- This includes the physical weights, either label, and mixtures. -/
structure Allowed (d : Device Ω b n) (H : E → Finset V) (A : E → V → ℤ) (w : ℝ)
    (t : Time (bins b) n → ℝ) (ε : ℝ) (R : V → (E → Ω) → ℝ) : Prop where
  reads : ∀ i, Uses (Thin.incident H i) (R i)
  low : ∀ i x, d.lower H i x ≤ R i x
  high : ∀ i x, ε * (R i x - d.lower H i x) ≤
    bath A w (strong b) t i (d.read ∘ x) - d.lower H i x

def label (G Q : V → (E → Ω) → ℝ) (ε : ℝ) (U : Finset V) (i : V) (x : E → Ω) :=
  if i ∈ U then G i x else G i x + (Q i x - G i x) / ε

theorem Bracket.allowed (h : Bracket d H A w t Q) (he : 0 < ε) (U : Finset V) :
    Allowed d H A w t ε (label (d.lower H) Q ε U) := by
  refine ⟨fun i x y hxy => ?_,fun i x => ?_,fun i x => ?_⟩
  · simp only [label,Device.lower,gate_uses _ _ _ _ x y hxy,h.reads i x y hxy]
  · unfold label
    split
    · exact le_rfl
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (h.low i x)) he.le)
  unfold label
  split
  · rw [sub_self,mul_zero]
    exact sub_nonneg.mpr ((h.low i x).trans (h.high i x))
  rw [add_sub_cancel_left,mul_div_cancel₀ _ he.ne']
  exact sub_le_sub_right (h.high i x) _

theorem Bracket.direct (h : Bracket d H A w t Q) (he : ε ≤ 1) : Allowed d H A w t ε Q :=
  ⟨h.reads,h.low,fun i x => (mul_le_of_le_one_left (sub_nonneg.mpr (h.low i x)) he).trans
    (sub_le_sub_right (h.high i x) _)⟩

def test (D R : V → (E → Ω) → ℝ) (ε : ℝ) (S : Finset V) (i : V) (x : E → Ω) :=
  if i ∈ S then ε * |R i x - D i x| else D i x

theorem Allowed.cost (h : Allowed d H A w t ε R) (he : 0 < ε) (he' : ε ≤ 1)
    {i : V} {x : E → Ω} {a : ℝ}
    (h₀ : d.lower H i x ≤ d.base H i x)
    (h₁ : d.base H i x ≤ a) (h₂ : bath A w (strong b) t i (d.read ∘ x) ≤ a) :
    ε * |R i x - d.base H i x| ≤ a - d.lower H i x := by
  rw [← abs_of_pos he,← abs_mul,abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (h.low i x) he.le,
      mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr h₀),h₁]
  nlinarith only [h.high i x,h₂,mul_le_mul_of_nonneg_left h₀ he.le]

variable [Fintype Ω] [Nonempty Ω] [Fintype V] [DecidableEq E]

theorem Calibrated.joint (h : Calibrated d J T w r t K) (hw : Wires H A)
    (he : 0 < ε) (he' : ε ≤ 1) (hq : Allowed d H A w t ε R) (S : Finset V) :
    mean (fun x => dens (scaleDens d.p d.g (touching H S)) univ x *
      ∏ i, test (d.base H) R ε S i x) ≤ r ^ S.card := by
  let _ : NeZero b := ⟨h.warm.scale.pos.ne'⟩
  have h₀ (v : V) (x : E → Ω) :
      0 ≤ d.lower H v x ∧ d.lower H v x ≤ d.base H v x :=
    gate_sandwich h.gn h.retained h.below _ _ _
  have hn (i : V) (x : E → Ω) : 0 ≤ test (d.base H) R ε S i x := by
    unfold test
    split
    · positivity
    exact center_nn _ h.gn _
  have hf (i : V) : Uses (Thin.incident H i) (test (d.base H) R ε S i) :=
    fun x y hxy => by simp only [test,Device.base,center_uses _ _ x y hxy,hq.reads i x y hxy]
  have hb (i : V) (x : E → Ω) :
      test (d.base H) R ε S i x ≤ bath A w (strength b) t i (d.read ∘ x) := by
    unfold test
    split
    · exact (hq.cost he he' (h₀ i x).2 (h.base_le hw i x)
        (bath_mono h.warm.low h.warm.high h.warm.time
          (by unfold strong; nlinarith [sq_nonneg (strength b)]) _ _ _)).trans
            (sub_le_self _ (h₀ i x).1)
    exact h.base_le hw i x
  refine joint_thermal (U:=d.short H) h.warm hw.link hw.ends hw.flat hw.degree h.nn h.charged
    h.raw hn hf hb (fun i hi x => ite_eq_right hi) h.rate h.small
    (tiny_pos (Real.one_le_exp (by positivity)) h.rate).le le_rfl h.spill_le
    (fun i _ => shortfall_uses (Thin.incident H i) d.cap d.g d.binsAt d.η) ?_ (fun i _ => h.estimate hw i)
  intro i hi x
  by_cases hx : rare H A d.read K (ball H i) x
  · rw [bit_false (not_not.mpr hx),mul_zero]
    exact shortfall_nn h.gn h.g_le h.retained h.below _ _ _
  rw [bit_true hx,mul_one,test,ite_eq_left hi]
  exact hq.cost he he' (h₀ i x).2 (center_le _ h.gn h.g_le _) (h.ordinary hw hx)

end Clock

end Phase
end Ohmic
