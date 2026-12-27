module

public import Ohmic.FlowBounds

/-! Domination of difference sources by two separate fields. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

namespace Flow

variable (r : Source Ω) (s t : NNReal)

structure Split (f a d : Cloud b) : Prop where
  diff : ∀ i, f i = a i - d i
  left : ∀ i, a i ≤ 0
  right : ∀ i, d i ≤ 0

theorem split_cloud (f : Cloud b) : ∃ a d, Split f a d := by
  have hm : BM (fun i => (b.ω i)⁻¹ * |f i|) := by
    simpa only [abs_mul,abs_of_pos (inv_pos.mpr (b.pos _))] using f.reg.abs
  refine ⟨⟨fun i => f i - |f i|, f.bm.sub f.bm.abs, ?_⟩,
    ⟨fun i => -|f i|, f.bm.abs.neg, ?_⟩,?_,?_,?_⟩
  · simpa only [mul_sub] using f.reg.sub hm
  · simpa only [mul_neg] using hm.neg
  · intro i; dsimp; ring
  · exact fun i => sub_nonpos.mpr (le_abs_self _)
  · exact fun i => neg_nonpos.mpr (abs_nonneg _)

variable {f a d g u v : Cloud b}

theorem Split.cov_le (hf : Split f a d) (hg : Split g u v) :
    cov f g ≤ cov a u + cov d v := by
  unfold cov
  rw [← integral_add ((a.reg.mul u.bm).int _) ((d.reg.mul v.bm).int _)]
  apply integral_mono ((f.reg.mul g.bm).int _)
    (((a.reg.mul u.bm).add (d.reg.mul v.bm)).int _)
  intro i
  dsimp only
  rw [hf.diff,hg.diff,mul_assoc,mul_assoc,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (b.pos i).le)
  linarith [mul_nonneg_of_nonpos_of_nonpos (hf.left i) (hg.right i),
    mul_nonneg_of_nonpos_of_nonpos (hf.right i) (hg.left i)]

structure Difference (r x y : Source Ω) : Prop where
  diff : ∀ i, r i = x i - y i
  left : ∀ i, 0 ≤ x i
  right : ∀ i, 0 ≤ y i

variable {x y : Source Ω}

theorem stays (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, a i ≤ 0) (i : Ω) : update x s a i ≤ 0 := by
  change c b s i * (a i + x i) - x i ≤ 0
  linarith [mul_nonpos_of_nonneg_of_nonpos (c_pos (b := b) s i).le (ha i),
    mul_le_mul_of_nonneg_right (c_le (b := b) s i) (hx i)]

theorem Split.next (hf : Split f a d) (hr : Difference r x y) :
    Split (update r s f) (update x s a) (update y s d) := by
  refine ⟨?_,stays s hr.left hf.left,stays s hr.right hf.right⟩
  intro i
  simp only [update,shifted,hf.diff,hr.diff]
  ring

theorem Split.log_le (hf : Split f a d) (hr : Difference r x y) :
    dlog x s a + dlog y s d ≤ dlog r s f + (s:ℝ)*2 * ∫ i, x i * y i ∂b.μ := by
  unfold dlog
  rw [← integral_add ((dlogBM x s a).int _) ((dlogBM y s d).int _), ← integral_const_mul,
    ← integral_add ((dlogBM r s f).int _) (((BM.const _).mul (x.bm.mul y.bm)).int _)]
  apply integral_mono (((dlogBM x s a).add (dlogBM y s d)).int _)
    (((dlogBM r s f).add ((BM.const _).mul (x.bm.mul y.bm))).int _)
  intro i
  simp only [shifted,hf.diff,hr.diff]
  have ha := mul_nonneg (w_nn (b := b) s i) (hr.left i)
  have hd := mul_nonneg (w_nn (b := b) s i) (hr.right i)
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha (hf.right i),
    mul_nonpos_of_nonneg_of_nonpos hd (hf.left i),
    mul_le_mul_of_nonneg_right (w_le (b := b) s i) (mul_nonneg (hr.left i) (hr.right i))]

end Flow


end Fock
end Ohmic
