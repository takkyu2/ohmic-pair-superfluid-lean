module

public import Ohmic.WindTwist

/-! Cauchy–Schwarz for the two twists and the strict sine-sector comparison. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

theorem same_axis (d : Bool) (θ : ℝ) :
    Z (Mwind d N β u ρ t U a) θ (-θ) =
      response d N β u ρ t U a (C θ) (C θ) + response d N β u ρ t U a (S θ) (S θ) := by
  rw [expansion]
  simp only [C,S,neg_mul,Real.cos_neg,Real.sin_neg,response,form,mul_neg,integral_neg,sub_neg_eq_add]

theorem even (K : Matrix) (θ φ : ℝ) : Z K (-θ) (-φ) = Z K θ φ := by
  simp only [Z,phase,neg_mul,← neg_add,Real.cos_neg]

theorem sign_bound (hβ : 0 ≤ β) (hu : u ≤ 0) (θ : ℝ) :
    0 ≤ Z (Mwind false N β u ρ t U a) θ (-θ) ∧
    Z (Mwind false N β u ρ t U a) θ θ ≤ Z (Mwind false N β u ρ t U a) θ (-θ) := by
  rw [same_axis,expansion]
  have h := response_psd N β u ρ t U a hβ hu (C θ) (cb ..)
  have g := response_psd N β u ρ t U a hβ hu (S θ) (sb ..)
  exact ⟨add_nonneg h g,by linarith only [g]⟩

theorem strict_bound (hβ : 0 < β) (hu : u ≤ 0) (hρ : ∀ j, 0 < ρ j univ) (θ : ℝ)
    (h : ∃ w, reachable N β t U a w ∧ Real.sin (θ*w) ≠ 0) :
    Z (Mwind false N β u ρ t U a) θ θ < Z (Mwind false N β u ρ t U a) θ (-θ) := by
  obtain ⟨w,hw,hs⟩ := h
  rw [same_axis,expansion]
  linarith only [response_strict N β u ρ t U a hβ hu hρ (S θ) (sb ..) w hw hs]

theorem CS (hβ : 0 ≤ β) (hu : u ≤ 0) (b c : ℤ → ℝ)
    (hb : BM (fun x => b (winding a x) * single N β t U x))
    (hc : BM (fun x => c (winding a x) * single N β t U x)) :
    response false N β u ρ t U a b c ^ 2 ≤
      response false N β u ρ t U a b b * response false N β u ρ t U a c c := by
  simp only [response,gram_identity β u ρ hβ hu]
  exact Gram.CS signalBM (hb.mul (dressBM ..)) (hc.mul (dressBM ..))

theorem sum_sq {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*c) (hy : y^2 ≤ b*d) : (x-y)^2 ≤ (a+b)*(c+d) := by
  have h := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hc)
  have hm : -(2*x*y) ≤ a*d+b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (a*d-b*c),h]
  linarith only [hx,hy,hm]

theorem twist_CS (hβ : 0 ≤ β) (hu : u ≤ 0) (θ φ : ℝ) :
    Z (Mwind false N β u ρ t U a) θ φ ^ 2 ≤
      Z (Mwind false N β u ρ t U a) θ (-θ) * Z (Mwind false N β u ρ t U a) (-φ) φ := by
  have he := even (Mwind false N β u ρ t U a) φ (-φ)
  rw [neg_neg] at he
  rw [he,same_axis,same_axis,expansion]
  have h := response_psd N β u ρ t U a hβ hu
  exact sum_sq (h _ (cb ..)) (h _ (sb ..)) (h _ (cb ..)) (h _ (sb ..))
    (CS N β u ρ t U a hβ hu _ _ (cb ..) (cb ..))
    (CS N β u ρ t U a hβ hu _ _ (sb ..) (sb ..))

variable {t a} {W : State V 1 → ℝ}

theorem twist_hole (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = W m)
    (θ φ : ℝ) :
    Z (Mwind true N β u ρ t W a) θ φ =
      Real.exp (-(β*u) * N) * Z (Mwind false N β (-u) ρ t W a) θ (-φ) := by
  rw [expansion,expansion,response_hole β u ρ hn ht ha hw,response_hole β u ρ hn ht ha hw]
  unfold S C
  simp only [Int.cast_neg,mul_neg,neg_mul,mul_sub]

theorem counter_twist (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = W m) (θ : ℝ) :
    Z (Mwind true N β u ρ t W a) θ (-θ) ≤ Z (Mwind true N β u ρ t W a) θ θ := by
  rw [twist_hole N β u ρ hn ht ha hw,neg_neg,twist_hole N β u ρ hn ht ha hw]
  exact mul_le_mul_of_nonneg_left (sign_bound N β (-u) ρ t W a hβ.le (by linarith) θ).2
    (Real.exp_pos _).le

end Ohmic.Fourier
