module

public import Ohmic.Matter

/-! A layer decomposition of the microscopic angular sum for every probe, on scalar tests alone. -/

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

/-- Parameters of the proof chosen once. The odd angle denominator and time resolution
are separate indices. The larger edge rate u provides room for analytic tilts. -/
structure Scheme (m : Matter) where
  s : Scale
  N : ℕ
  K : ℕ
  a : ℝ
  f : ℝ
  v : ℝ
  L : ℝ
  u : ℝ
  T : ℝ
  r : ℝ
  η : ℝ
  θ : ℝ
  ε : ℝ
  W : ℝ

namespace Scheme

variable {m : Matter} (c : Scheme m)

def rule (k : ℕ) : Recipe := ⟨c.K,c.N,k,m.J,c.a,c.f,c.v,c.s.t,c.s.l,c.L⟩

structure Fixed : Prop where
  room : m.J < c.u
  cutoff : c.K ≤ bins m.b
  weight : m.d.Window (holeRange (2*c.K+1)) c.v c.η
  prices : ∀ k, Nonempty (Tariff (c.rule k) c.W)
  cover : m.C^2/(1-m.w) ≤ strong m.b^2/(1-c.W)
  power : strong m.b ≤ m.C
  small : 0 < c.ε
  tiny : c.ε < 1
  gap : 2^6 * c.r ≤ c.ε * LocalSum.budget
  odds : 2*c.ε ≤ c.s.r^6 * (1-c.ε)

/-- Entirely numerical tests. They involve no spatial graph or observables. -/
structure Fine (k n : ℕ) : Prop where
  fixed : c.Fixed
  time : 0 < n
  ready : (c.rule k).Ready m.b n c.u c.T m.w c.r c.η c.θ

variable {c} {k n : ℕ} {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup X] [Fintype X] {S : Finset (Fin (bins m.b))}
    {H : E → Finset V} {A : E → V → ℤ}

theorem Fixed.mask (h : c.Fixed) : ∃ S : Finset (Fin (bins m.b)), S.card = c.K := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=univ (α:=Fin (bins m.b))) (n:=c.K)
    (by simpa using h.cutoff)
  exact ⟨S,hs⟩

namespace Fine

variable (h : c.Fine k n)
include h

theorem proper : m.Proper :=
  ⟨h.fixed.weight.proper,h.ready.valid.jump,h.ready.warm.low,h.ready.wsmall,
    (strong_pos m.blocks).trans_le h.fixed.power⟩

omit [Fintype V] in
theorem controls (hw : Wires H A) (hs : S.card = c.K)
    (ξ ζ : E → Ch X) (hm : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) :
    Control ((c.rule k).machine S n m.J c.η c.θ) H A ((c.rule k).observe S m.d H A m.w m.C)
      (4*m.J) c.T m.w c.r c.ε 2 (instant (bins m.b) n) c.K ((c.rule k).dualRead S ξ ζ)
      (fun e => (c.rule k).response (ξ e * ζ e)) (backwards m.b n) := by
  obtain ⟨u⟩ := h.fixed.prices k
  have hr := h.ready.raise h.fixed.room.le
  exact ⟨hw,hr.calibrate hs,hr.bracket h.fixed.weight hs hw u h.time h.fixed.cover h.fixed.power,
    (c.rule k).observe_rev _ _ _ _ _ _,(c.rule k).reflects _ _ _ _ _ _ _,
    h.ready.valid.splits S ξ ζ (fun e => reads_of_mesh hm _) _ _,
    fun e x => h.ready.payment _ x _,by norm_num,h.fixed.small,h.fixed.tiny,h.fixed.gap⟩

theorem layers (hw : Wires H A) (ξ ζ : E → Ch X)
    (hm : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (P : Probe X) :
    c.s.Layers H (fun e => ξ e * ζ e) P (m.angle H A n ξ ζ) := by
  obtain ⟨S,hs⟩ := h.fixed.mask
  rw [m.angle_hidden H A (c.rule k) S]
  exact Control.layers (a:=(c.rule k).total⁻¹) c.s (fun e => ξ e * ζ e)
    (h.controls hw hs ξ ζ hm) (inv_pos.mpr h.ready.valid.total_pos).le h.fixed.odds P

end Fine
end Scheme

end Clock

end Phase
end Ohmic
