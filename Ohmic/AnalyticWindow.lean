module

public import Ohmic.Generator

/-! Establish the uniform analytic disk for either channel, on any allowed graph and at every mesh angle. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V X : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X] {m : Matter} {c : Scheme m} {q ρ : ℝ}
    {k n : ℕ} {H : E → Finset V} {A : E → V → ℤ}

def ray (u : E → ℝ) (z : ℂ) (i : E) := z * u i

structure Disk (F : (E → ℂ) → ℂ) (R B : ℝ) : Prop where
  rad : 0 < R
  const : 0 < B
  entire : ∀ u, Differentiable ℂ (fun z => F (ray u z))
  mirror : ∀ u : E → ℝ, F (fun e => -(u e:ℂ)) = star (F (fun e => (u e:ℂ)))
  nz : ∀ u, (∀ i, ‖u i‖ ≤ R) → F u ≠ 0
  change : ∀ u v, (∀ i, ‖u i‖ ≤ R) → (∀ i, ‖v i‖ ≤ R) →
    ∀ e, (∀ i, i ≠ e → u i = v i) → ‖F u‖ ≤ B * ‖F v‖

variable {S : Finset (Fin (bins m.b))}

theorem angle_positive (ht : c.Fine k n) (hw : Wires H A) (ξ ζ : E → Ch X)
    (hm : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (x : X) :
    0 < m.angle H A n ξ ζ x := by
  obtain ⟨S,hs⟩ := ht.fixed.mask
  have h := ht.controls hw hs ξ ζ hm
  rw [m.angle_hidden _ _ (c.rule k) S]
  exact h.temp.positive hw h.εpos h.εlt.le (h.bracket.direct h.εlt.le)
    (h.edge.tilt h.dual h.temp.nn h.one h.price x) h.gap h.even

omit [Fintype V] in
theorem cluster_ready (hc : c.works q) (ht : c.Fine k n) (hw : Wires H A)
    (hs : S.card = c.K) :
    Cluster ((c.rule k).machine S n c.u c.η c.θ) H A ((c.rule k).observe S m.d H A m.w m.C)
      (4*c.u) c.T m.w c.r c.ε (instant (bins m.b) n) c.K := by
  obtain ⟨u⟩ := ht.fixed.prices k
  exact ⟨hw,ht.ready.calibrate hs,ht.fixed.small,ht.fixed.tiny.le,hc.2.1,
    (ht.ready.bracket ht.fixed.weight hs hw u ht.time ht.fixed.cover ht.fixed.power).direct ht.fixed.tiny.le⟩

omit [Fintype V] in
theorem guarded (ht : c.Fine k n) (hw : Wires H A) (hs : S.card = c.K)
    (hr : Reserve m.J c.u ρ) (ξ ζ : E → Ch X)
    (hm : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (x : X) (s : Bool)
    (a : E → ℂ) (ha : ∀ i, ‖a i‖ ≤ edgeRadius c.T ρ) :
    Guard ((c.rule k).machine S n c.u c.η c.θ)
      (bias (paint (liftRaw m.b m.J) ((c.rule k).dualRead S ξ ζ) x) a (charges (c.rule k) S s)) := by
  have h := ht.controls hw hs ξ ζ hm
  refine (shift_paint (P:=c.rule k) S hr ht.proper.jump.le _ x s).guard ha
    (ht.ready.calibrate hs) rfl ?_
  exact paint_mass h.edge h.dual h.temp.nn h.price x

theorem generator_disk (hc : c.works q) (ht : c.Fine k n) (hw : Wires H A)
    (hr : Reserve m.J c.u ρ) (ξ ζ : E → Ch X)
    (hm : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (x : X) (s : Bool) :
    Disk (generator H A m n ξ ζ x s) (edgeRadius c.T ρ) (64 * envelope c.T) := by
  obtain ⟨S,hs⟩ := ht.fixed.mask
  have h := cluster_ready hc ht hw hs
  have hg := guarded ht hw hs hr ξ ζ hm x s
  refine ⟨radius_positive _ hr.1,mul_pos (by norm_num) (Real.exp_pos _),?_,
    conjugate_generator H A m n ξ ζ x s,?_,?_⟩
  · intro u
    unfold generator pairing ray
    fun_prop
  · intro u hu
    rw [generator_hidden _ _ _ _ _ _ _ _ (c.rule k) S]
    exact h.nonzero (hg u hu)
  intro u v hu hv e he
  rw [generator_hidden _ _ _ _ _ _ _ _ (c.rule k) S,
    generator_hidden _ _ _ _ _ _ _ _ (c.rule k) S]
  exact h.ratio (hg u hu) (hg v hv) (e:=e) (fun i hi => by funext y; simp [bias,he i hi])

end Clock.Dyson

end Phase
end Ohmic
