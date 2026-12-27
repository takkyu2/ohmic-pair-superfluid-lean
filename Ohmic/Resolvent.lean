module

public import Ohmic.Gap
public import Mathlib.Analysis.SumIntegralComparisons

/-! A quadratic resolvent estimate via telescoping heat differences. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

namespace Band

variable (D : Band b) (r : Source Ω)

theorem rectangle_rule {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0))
    {h : ℝ} (hh : 0 < h) (n : ℕ) :
    h * ∑ k ∈ Finset.range (n+1), f (k*h) ≤ h * f 0 + ∫ x in (0:ℝ)..n*h, f x := by
  have ha : AntitoneOn (fun x => f (x*h)) (Icc 0 (0 + n : ℝ)) :=
    fun x hx y hy hxy => hf (mul_nonneg hx.1 hh.le) (mul_nonneg hy.1 hh.le)
      (mul_le_mul_of_nonneg_right hxy hh.le)
  have he := mul_le_mul_of_nonneg_left ha.sum_le_integral hh.le
  simp only [intervalIntegral.integral_comp_mul_right f hh.ne',zero_mul,zero_add,smul_eq_mul,
    mul_inv_cancel_left₀ hh.ne'] at he
  rw [Finset.sum_range_succ',Nat.cast_zero, zero_mul,mul_add,add_comm]
  exact add_le_add le_rfl he

theorem corr_vanish {h : ℝ} (hh : 0 < h) (f g : Cloud b) :
    Tendsto (fun n : ℕ => D.corr r (n*h) f g) atTop (𝓝 0) := by
  let R := fun i => (b.ω i)⁻¹ * D.high r f i * D.high r g i
  have hr : BM R := (D.high r f).reg.mul (D.high r g).bm
  rw [show (0:ℝ) = ∫ _ : Ω, (0:ℝ) ∂b.μ from (integral_zero _ _).symm]
  refine tendsto_integral_of_dominated_convergence (fun i => |R i|)
    (F := fun (n : ℕ) i => dec b (n*h) i * R i)
    (fun n => (D.corrBM r (by positivity) f g).meas.aestronglyMeasurable)
    (hr.abs.int _) (fun n => .of_forall fun i => ?_) (.of_forall fun i => ?_)
  · rw [Real.norm_eq_abs,abs_mul,dec,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (b.pos i).le)))
  · have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hh).atTop_mul_const (b.pos i))
    simpa only [zero_mul,Function.comp_def,dec] using hl.mul_const (R i)

theorem q_vanish {h : ℝ} (hh : 0 < h) (v w : Vec (Cloud b)) :
    Tendsto (fun n : ℕ => br (D.qK r (n*h)) v w) atTop (𝓝 0) := by
  have he (f g : Cloud b) : Tendsto (fun n : ℕ => D.qK r (n*h) f g) atTop (𝓝 0) := by
    have hl := ((D.corr_vanish r hh f g).rexp.sub_const 1).const_mul (D.base r f g)
    simpa [qK] using hl
  simpa [br] using br_tendsto (K := fun n : ℕ => D.qK r (n*h))
    (L := fun _ _ => 0) he v w

theorem telescoping {h : ℝ} (hh : 0 < h) (v w : Vec (Cloud b)) (n : ℕ) :
    2*h*(br (D.qK r 0) v w - br (D.qK r (n*h)) v w) +
      (br (D.qK r (n*h)) v v - br (D.qK r (n*h+h)) v v) ≤
    h * br (D.highE r) v v + h^2 * ∑ k ∈ Finset.range n, br (D.qK r (k*h)) w w := by
  induction n with
  | zero => simpa using D.step r hh.le v
  | succ n ih =>
    have ht := D.finite_diff r (s := n*h) (by positivity) hh.le v w
    rw [Nat.cast_succ,add_mul,one_mul,Finset.sum_range_succ]
    linarith

theorem grid {h : ℝ} (hh : 0 < h) (v w : Vec (Cloud b))
    {B : ℝ} (hB : ∀ T : ℝ, 0 ≤ T → (∫ s in (0:ℝ)..T, br (D.qK r s) w w) ≤ B) :
    2 * br (D.qK r 0) v w ≤ br (D.highE r) v v + (h * br (D.qK r 0) w w + B) := by
  have hl : Tendsto (fun n : ℕ => 2*(br (D.qK r 0) v w - br (D.qK r ((↑(n+1):ℝ)*h)) v w))
      atTop (𝓝 (2 * br (D.qK r 0) v w)) := by
    simpa using ((D.q_vanish r hh v w).comp (tendsto_add_atTop_nat 1)
      |>.const_sub (br (D.qK r 0) v w) |>.const_mul 2)
  refine le_of_tendsto hl (.of_forall fun n => ?_)
  have hm : AntitoneOn (fun s => br (D.qK r s) w w) (Ici 0) :=
    fun _ ha _ _ hab => D.q_mono r ha hab w
  have h1 := D.telescoping r hh v w (n+1)
  have h2 := D.q_mono r (s := (↑(n+1):ℝ)*h) (by positivity) (le_add_of_nonneg_right hh.le) v
  have h3 := (rectangle_rule hm hh n).trans (add_le_add le_rfl (hB (n*h) (by positivity)))
  apply le_of_mul_le_mul_left _ hh
  linarith [mul_le_mul_of_nonneg_left h3 hh.le]

theorem inverse (v w : Vec (Cloud b))
    {B : ℝ} (hB : ∀ T : ℝ, 0 ≤ T → (∫ s in (0:ℝ)..T, br (D.qK r s) w w) ≤ B) :
    2 * br innerK (D.excited r v) w ≤ br (D.highE r) v v + B := by
  rw [excited,br_sub,br_proj, ← D.br_q_zero r]
  have hl : Tendsto (fun n : ℕ => br (D.highE r) v v +
      (1/((n:ℝ)+1) * br (D.qK r 0) w w + B)) atTop (𝓝 (br (D.highE r) v v + B)) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (br (D.qK r 0) w w) |>.add_const B |>.const_add (br (D.highE r) v v))
  exact ge_of_tendsto hl (.of_forall fun n => D.grid r (by positivity) v w hB)

theorem inverse_scaled (v w : Vec (Cloud b)) {a : ℝ} (ha : 0 < a) (h : ℝ)
    {B : ℝ} (hB : ∀ T : ℝ, 0 ≤ T → (∫ s in (0:ℝ)..T, br (D.qK r s) w w) ≤ B) :
    2 * h * br innerK (D.excited r v) w ≤ a * br (D.highE r) v v + h^2/a * B := by
  have he (T : ℝ) (hT : 0 ≤ T) :
      (∫ s in (0:ℝ)..T, br (D.qK r s) ((h/a) • w) ((h/a) • w)) ≤ (h/a)^2 * B := by
    simp only [br_smul, br_smul',intervalIntegral.integral_const_mul,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (hB T hT) (sq_nonneg _)
  have hi := D.inverse r v ((h/a) • w) he
  rw [br_smul'] at hi
  convert mul_le_mul_of_nonneg_left hi ha.le using 1 <;> field_simp


end Band

end Fock
end Ohmic
