module

public import Ohmic.MirrorTrace
public import Ohmic.SliceFill

/-! A strictly positive Fourier trace at two independent twists, including signed hopping. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fourier

open Classical

variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

open Mirror

def dataAt (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)
    (θ : ℝ) : Slice.Data V M := ⟨β,U,t,a,θ⟩

theorem at_angles (s : Bool) (θ φ : ℝ) :
    Z (Mwind s N β u ρ t U a) θ φ =
      ∫ p, value s ρ u (dataAt β t U a θ) (dataAt β t U a φ) β N p
        ∂(paths V M (rate M β t)).prod (paths V M (rate M β t)) := by
  have h := influenceBM (M:=M) β u ρ s
  have c := (cb N β t U a θ).formTerm (cb N β t U a φ) h
  have d := (sb N β t U a θ).formTerm (sb N β t U a φ) h
  rw [expansion,response,response,form,form,← integral_sub (c.int _) (d.int _)]
  simp only [value,Complex.mul_re,re_phased,im_phased,sub_mul]
  rfl

theorem at_lower (hβ : 0 ≤ β) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (s : Bool) (θ φ : ℝ) :
    ∑ p : Duo V M with allowed N p, Real.exp
      (-(β * level s ρ u (some p) + β * U p.1 + β * U p.2)) ≤
        Z (Mwind s N β u ρ t U a) θ φ := by
  rw [at_angles]
  exact trace_lower s ρ u (dataAt β t U a θ) (dataAt β t U a φ) hβ ⟨ht,ha⟩ ⟨ht,ha⟩ N

theorem all_angles (hβ : 0 ≤ β) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (s : Bool) (θ φ : ℝ) :
    0 < Z (Mwind s N β u ρ t U a) θ φ := by
  obtain ⟨m,hm⟩ := Slice.fill hN
  refine lt_of_lt_of_le ?_ (at_lower N β u ρ t U a hβ ht ha s θ φ)
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨(m,m),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hm⟩⟩

end Ohmic.Fourier
