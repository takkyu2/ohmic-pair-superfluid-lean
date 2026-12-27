module

public import Ohmic.Coin

/-! From one-edge tests and an occupation bracket to the comparison theorem for any probe. -/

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

variable {E V Ω X : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] [AddCommGroup X] [Fintype X] {b n K : ℕ}
    {ε J T w r a c : ℝ} {d : Device Ω b n} {φ : E → Ω → Ch X} {k : E → X → ℝ}
    {H : E → Finset V} {A : E → V → ℤ} {Q : V → (E → Ω) → ℝ}
    {rev : Ω ≃ Ω} {t : Time (bins b) n → ℝ}

structure Control (d : Device Ω b n) (H : E → Finset V) (A : E → V → ℤ)
    (Q : V → (E → Ω) → ℝ) (J T w r ε c : ℝ) (t : Time (bins b) n → ℝ) (K : ℕ)
    (φ : E → Ω → Ch X) (k : E → X → ℝ) (rev : Ω ≃ Ω) : Prop where
  graph : Wires H A
  temp : Calibrated d J T w r t K
  bracket : Bracket d H A w t Q
  even : ∀ i y, Q i (rev ∘ y) = Q i y
  dual : Reflection d rev φ
  edge : Splits d φ k
  price : ∀ e x, 1 ≤ c * (k e x * normalizer d.p d.g)
  one : 1 ≤ c
  εpos : 0 < ε
  εlt : ε < 1
  gap : c^6 * r ≤ ε * LocalSum.budget

namespace Control

variable (h : Control d H A Q J T w r ε c t K φ k rev)
include h

omit [Fintype V] [Nonempty Ω] [DecidableEq E] [Fintype X] in
theorem nn (U : Finset V) (i : V) (x : E → Ω) : 0 ≤ label (d.lower H) Q ε U i x :=
  le_trans (gate_sandwich h.temp.gn h.temp.retained h.temp.below _ _ _).1
    ((h.bracket.allowed h.εpos U).low i x)

omit [Nonempty Ω] [DecidableEq E] [Fintype X] [Fintype V] in
theorem invariant (U : Finset V) (i : V) (y : E → Ω) :
    label (d.lower H) Q ε U i (rev ∘ y) = label (d.lower H) Q ε U i y := by
  simp only [label,h.even,h.dual.lower H i y]

theorem pos (U : Finset V) (x : X) :
    0 < value d.p φ (label (d.lower H) Q ε U) x :=
  h.temp.positive h.graph h.εpos h.εlt.le (h.bracket.allowed h.εpos U)
    (h.edge.tilt h.dual h.temp.nn h.one h.price x) h.gap (h.invariant U)

theorem odds {q : ℝ} (hs : 2*ε ≤ q*(1-ε)) {v : V} {U : Finset V} (hv : v ∉ U) (x : X) :
    layer d.p φ (d.lower H) Q ε U x ≤ q * layer d.p φ (d.lower H) Q ε (insert v U) x := by
  refine coin_transfer h.εpos h.εlt hs hv (h.pos _ x).le ?_
  exact h.temp.compare h.graph h.εpos h.εlt.le (h.bracket.allowed h.εpos U)
    (h.bracket.allowed h.εpos (insert v U)) (h.edge.tilt h.dual h.temp.nn h.one h.price x)
    h.gap (h.invariant _) (h.invariant _) (v:=v) fun i hi => by
      funext y
      simp [label,hi]

end Control

theorem Control.layers (s : Scale) (χ : E → Ch X)
    (h : Control d H A Q J T w r ε c t K φ (fun e x => a * bond s.active (χ e) x) rev)
    (ha : 0 ≤ a) (hs : 2*ε ≤ s.r^6 * (1-ε)) (P : Probe X) :
    s.Layers H χ P (value d.p φ Q) := by
  refine ⟨layer d.p φ (d.lower H) Q ε,layers_sum _ _ _ _ h.εpos,?_,?_,?_⟩
  · intro U
    rw [← map_zero P.z]
    exact P.mono fun x => mul_nonneg (coin_nn h.εpos.le h.εlt.le _) (h.pos U x).le
  · intro i S hi
    rw [← smul_eq_mul,← map_smul]
    exact P.mono (h.odds hs hi)
  intro U
  obtain ⟨u,hu,he⟩ := good_residual ha s χ h.edge h.graph.ends h.bracket.reads ε h.temp.nn (h.nn U)
  refine ⟨fun x => coin ε U * u x,hu.scale (coin_nn h.εpos.le h.εlt.le U),?_⟩
  funext x
  rw [layer,he,Pi.mul_apply,Pi.mul_apply,mul_left_comm]

end Clock

end Phase
end Ohmic
