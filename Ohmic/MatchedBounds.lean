module

public import Ohmic.MatchedTrace

/-! Counter-winding inequalities beyond a common species-diagonal potential. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Matched

open Classical

open Ohmic.Fourier
variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {N : ℕ} (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    {t : V × V → ℝ} {U W : State V 1 → ℝ} {a : V × V → ℤ} {c : ℝ}

theorem free {K H : Fourier.Matrix} {r : ℝ} (h : ∀ w v, K w (-v) = r * H w v)
    (hr : 0 < r) (hp : ∀ θ φ, 0 < Z H θ φ) (β x y : ℝ) :
    -Real.log (Z K x y) / β = -Real.log r / β + -Real.log (Z H x (-y)) / β := by
  rw [twist h, Real.log_mul hr.ne' (hp x _).ne',neg_add,add_div]

theorem bounds (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = U m + c)
    (S : Finset ℤ) (b : ℤ → ℝ) (w v : ℤ) (θ φ ℓ volume : ℝ)
    (hℓ : 0 < ℓ) (hv : 0 < volume) :
    let K := commonMatrix N β u ρ t U W a
    let H := Mwind false N β (-u) ρ t U a
    let F := fun x y => -Real.log (Z K x y) / β
    K w (-v) = Real.exp (-(β*u)*N - β*c) * H w v ∧ |K w w| ≤ K w (-w) ∧
    0 ≤ quad (fun i j => K i (-j)) S b ∧ 0 < Z K θ φ ∧
    F θ θ + F φ φ ≤ 2 * F θ φ ∧ F θ θ ≤ F θ (-θ) ∧
    drag K β ℓ volume = -drag H β ℓ volume ∧ drag K β ℓ volume ≤ 0 ∧
    ((∀ j, 0 < ρ j univ) →
      ((∃ i ∈ S, reachable N β t U a i ∧ b i ≠ 0) → 0 < quad (fun i j => K i (-j)) S b) ∧
      ((∃ i, reachable N β t U a i ∧ i ≠ 0) → drag K β ℓ volume < 0) ∧
      ((∃ i, reachable N β t U a i ∧ Real.sin (θ*i) ≠ 0) → F θ θ < F θ (-θ))) := by
  have h := identity β u ρ hn ht ha hw
  have g := neg_nonpos.mpr hu
  have hr := Real.exp_pos (-(β*u)*N - β*c)
  have hp := all_angles N β (-u) ρ t U a hβ.le (by omega) ht ha false
  have hd := mixed h hr hp β ℓ volume
  have he := normalized_drag N β (-u) ρ t U a hβ g (by omega) ht ha hℓ hv
  have hf := free_diff N β (-u) ρ t U a hβ g (by omega) ht ha θ (-φ)
  dsimp only at hf ⊢
  rw [neg_neg] at hf
  rw [gram h, hd, free h hr hp, free h hr hp, free h hr hp, free h hr hp, neg_neg]
  refine ⟨h w v,?_,mul_nonneg hr.le (gram_psd N β (-u) ρ t U a hβ g S b),?_,
    ?_,add_le_add_right hf.2.1 _,rfl,neg_nonpos.mpr he.1,
    fun hρ => ⟨fun hs => mul_pos hr (gram_pd N β (-u) ρ t U a hβ g hρ S b hs),
      fun hs => neg_neg_of_pos (he.2 hρ hs),fun hs => add_lt_add_right (hf.2.2 hρ hs) _⟩⟩
  · have hw' := h w (-w)
    rw [neg_neg] at hw'
    rw [hw',h,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (Reverse.diagonal N β (-u) ρ U hβ g ht ha w) hr.le
  · rw [twist h]
    exact mul_pos hr (hp ..)
  · linarith only [hf.1]

end Ohmic.Matched
