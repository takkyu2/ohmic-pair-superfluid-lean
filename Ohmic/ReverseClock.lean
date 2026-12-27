module

public import Ohmic.ReverseLine

/-! Path measure, one-species amplitudes and the local contact action under reversal. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Reverse

open Classical

variable {V : Type} {M : ℕ} [Fintype V]

theorem amplitude {N : ℕ} {β : ℝ} {t : V × V → ℝ} (ht : ∀ e, t e.swap = t e)
    (U : State V M → ℝ) (x : Line V M) :
    single N β t U (rev x) = single N β t U x := by
  have hn : number (rev x) = number x := rfl
  simp only [single,legal_iff,hn]
  split
  · rename_i h
    have hμ : MeasurePreserving mirror unitTime unitTime := time_preserved
    have he : (∫ s, U (state (rev x) s) ∂unitTime) = ∫ s, U (state x s) ∂unitTime := by
      rw [← hμ.integral_comp']
      exact integral_congr_ae ((state_ae h.1).mono fun _ hh => congrArg U hh)
    rw [he]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [jump_factor h.1]
      simp [ht]
  rfl

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem preserves (r : ℝ) : MeasurePreserving rev (paths V M r) (paths V M r) := by
  let d : ∀ n, Labels V M n → Labels V M n :=
    fun _ l => (l.1, fun i => (l.2 i).swap)
  have hd : ∀ n, Function.Involutive (d n) := by
    rintro n ⟨x,e⟩
    simp [d]
  refine path_transform rev_meas d hd (fun _ f i => 1-f i)
    (fun n => measurePreserving_pi (fun _ : Fin n => unitTime) (fun _ => unitTime)
      (fun _ => time_preserved)) ?_ r
  intro n
  funext q
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  by_cases hi : i < n <;> simp [place,rev,hi]

theorem reflect_pair (r : ℝ) (f : Line V M × Line V M → ℝ) :
    (∫ p, f p ∂(paths V M r).prod (paths V M r)) =
    ∫ p, f (rev p.1,rev p.2) ∂(paths V M r).prod (paths V M r) := by
  let e : Line V M ≃ᵐ Line V M := ⟨⟨rev,rev,inv,inv⟩,rev_meas,rev_meas⟩
  let μ := paths V M r
  have hp : MeasurePreserving (e.prodCongr e) (μ.prod μ) (μ.prod μ) :=
    (preserves _).prod (preserves _)
  exact (hp.integral_comp' f).symm

omit [MeasurableSingletonClass V] in
theorem overlap_rev {x y : Line V M} (hx : legal x) (hy : legal y) :
    overlap (rev x) (rev y) = overlap x y := by
  let e := (MeasurableEquiv.refl V).prodCongr mirror
  let μ := (Measure.count : Measure V).prod unitTime
  have hp : MeasurePreserving e μ μ := (MeasurePreserving.id _).prod time_preserved
  rw [overlap,overlap,← hp.integral_comp']
  apply integral_congr_ae
  have h : ∀ᵐ p ∂μ, state (rev x) (1-p.2) = state x p.2 ∧ state (rev y) (1-p.2) = state y p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := Measure.count) (ν := unitTime)).ae
      ((state_ae hx).and (state_ae hy))
  filter_upwards [h] with p h'
  change occ (rev x) p.1 (1-p.2) * occ (rev y) p.1 (1-p.2) = _
  simp only [occ,h'.1,h'.2]

end Ohmic.Reverse
