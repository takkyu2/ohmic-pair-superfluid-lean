module

public import Ohmic.Sharp

/-! An exact variational minimum over finite conserved sectors, without eigenvectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Split

open Classical

variable {X Y ι : Type} {N H : Ker X} {M G : Ker Y} {e f : ℝ}

theorem Sharp.via (h : Sharp N H e) (r : Y → X) (hr : Function.Surjective r)
    (hn : ∀ x y, M x y = N (r x) (r y)) (he : ∀ x y, G x y = H (r x) (r y)) :
    Sharp M G e := by
  rw [funext (fun x => funext (hn x)),funext (fun x => funext (he x))]
  exact h.surj hr

/-- `l` is below every sector value, and every common lower bound is at most `l`. -/
def Least (s : Finset ι) (b : ι → ℝ) (l : ℝ) : Prop :=
  (∀ i ∈ s, l ≤ b i) ∧ (∀ a : ℝ, (∀ i ∈ s, a ≤ b i) → a ≤ l)

theorem Sharp.sectors (h : Sharp N H e) (s : Finset ι) (r : X → ι) (hr : ∀ x, r x ∈ s)
    (h0 : ∀ x y, r x ≠ r y → N x y = 0 ∧ H x y = 0)
    (b : ι → ℝ) (hb : ∀ i ∈ s, Sharp (fun x y : {x // r x = i} => N x.val y.val)
      (fun x y => H x.val y.val) (b i)) : Least s b e := by
  constructor
  · intro i hi
    exact (hb i hi).lower (h.bound.pull Subtype.val)
  intro a ha
  apply h.lower
  apply PSD_pieces s r hr
  · intro x y hxy
    obtain ⟨h1,h2⟩ := h0 x y hxy
    simp [h1,h2]
  exact fun i hi => (hb i hi).relax (ha i hi)

theorem Least.compare {s : Finset ι} {a b : ι → ℝ} {c d : ℝ}
    (ha : Least s a e) (hb : Least s b f) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, |a i - c*b i| ≤ d) : |e - c*f| ≤ d := by
  rw [abs_le]
  constructor
  · have he := ha.2 (c*f-d) fun i hi => by
      linarith only [(abs_le.mp (h i hi)).1,mul_le_mul_of_nonneg_left (hb.1 i hi) hc]
    linarith
  rcases hc.eq_or_lt with he|he
  · subst c
    have hs : s.Nonempty := by
      by_contra hs
      exact (lt_add_one e).not_ge (ha.2 _ fun i hi => (hs ⟨_,hi⟩).elim)
    obtain ⟨i,hi⟩ := hs
    linarith only [ha.1 i hi,(abs_le.mp (h i hi)).2]
  have hh := hb.2 ((e-d)/c) fun i hi => by
    rw [div_le_iff₀ he]
    linarith only [ha.1 i hi,(abs_le.mp (h i hi)).2]
  rw [div_le_iff₀ he] at hh
  linarith

end Ohmic.Fock.Split
