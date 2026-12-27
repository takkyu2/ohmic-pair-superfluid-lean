module

public import Ohmic.CutCurrent

/-! Volume-independent comparison parameters chosen before the microscopic occupation scale. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


structure Scale where
  t : ℝ
  l : ℝ
  a : ℝ
  r : ℝ
  ok : Bessel.broad t l a
  strict : 0 < a
  pos : 0 < r
  small : r ≤ 1/2
  odds : 8*r*Real.exp (2*t) ≤ a*Bessel.I t 0

namespace Scale

theorem available : ∀ᶠ t : ℝ in atTop, ∀ᶠ l : ℝ in atTop, ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∃ s : Scale, s.t = t ∧ s.l = l ∧ s.a = a := by
  filter_upwards [Bessel.scale_exists] with t ht
  filter_upwards [ht] with l hl
  filter_upwards [hl,self_mem_nhdsWithin] with a h ha
  have ha' : 0 < a := ha
  let r := min (1/2:ℝ) (a*Bessel.I t 0 / (8*Real.exp (2*t)))
  have hr : 0 < r := lt_min (by norm_num)
    (div_pos (mul_pos ha' (Bessel.pos h.1 _)) (by positivity))
  have he : 8*r*Real.exp (2*t) ≤ a*Bessel.I t 0 := by
    rw [mul_comm 8, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  exact ⟨⟨t,l,a,r,h,ha',hr,min_le_left ..,he⟩,rfl,rfl,rfl⟩

theorem exists_scale : Nonempty Scale := by
  obtain ⟨_,ht⟩ := available.exists
  obtain ⟨_,hl⟩ := ht.exists
  obtain ⟨_,s,_⟩ := hl.exists
  exact ⟨s⟩

variable (s : Scale)

def w := Bessel.blend s.t s.l s.a

def active := Bessel.core s.t s.l

theorem temp : 0 < s.t := s.ok.1

theorem aux : 0 < s.l := zero_lt_one.trans_le s.ok.2.1

theorem good : Planar.Good s.w := Planar.blend_good s.ok

theorem sym : Mirror s.w := Bessel.blend_even s.t s.l s.a

theorem wt : Weight s.w := s.good.mass

theorem heavy (j : ℤ) : 0 < s.w j := s.good.gentle.1 j

theorem ferromagnetic : Ferro s.active (Ferro.floorCore s.t s.l) :=
  Ferro.core s.temp s.aux

theorem positive {X : Type} [AddCommGroup X] [Fintype X] (χ : Ch X) (x : X) :
    0 < bond s.w χ x := by
  rw [w,bond_blend s.temp s.aux]
  exact add_pos (s.ferromagnetic.full χ x) (mul_pos s.strict (Bessel.pos s.temp _))

variable {E V X : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X]

def Layers (H : E → Finset V) (χ : E → Ch X) (P : Probe X) (p : X → ℝ) :=
  ∃ g : Finset V → X → ℝ, p = ∑ t, g t ∧ (∀ t, 0 ≤ P.z (g t)) ∧
    Odds.high (fun t => P.z (g t)) (s.r^6) ∧
    ∀ t, ∃ u, Safe u ∧ g t = Probe.edgeSet (fun i => bond s.active (χ i)) (Thin.inside H t) * u

theorem layers {H : E → Finset V} (hz : ∀ v, (Thin.incident H v).card ≤ 6)
    (hc : ∀ i, (H i).card ≤ 2) {χ : E → Ch X} {P : Probe X} {p : X → ℝ}
    (h : s.Layers H χ P p) :
    P.z p * P.n (fun x => ∏ i, bond s.w (χ i) x) ≤
      P.z (fun x => ∏ i, bond s.w (χ i) x) * P.n p := by
  obtain ⟨g,rfl,hn,hw,he⟩ := h
  exact bessel_comparison P hz hc χ s.temp s.aux s.strict.le s.pos.le s.small s.odds hn hw he

end Scale

end Phase
end Ohmic
