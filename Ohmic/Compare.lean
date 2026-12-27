module

public import Ohmic.Ports

/-! Annealed comparison on an arbitrary graph of bounded degree, for correlations and for the whole twist profile. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


namespace Thin

variable {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [AddCommGroup X] [Fintype X] {H : E → Finset V} {r : ℝ}

def group (H : E → Finset V) (r : ℝ) (w : Finset V → X → ℝ) (s : Finset E) : X → ℝ :=
  ∑ t, lottery H r t s • w t

variable {w : Finset V → X → ℝ} {z : ℕ}

omit [Fintype X] [AddCommGroup X] in
theorem groups (H : E → Finset V) (r : ℝ) (w : Finset V → X → ℝ) :
    ∑ s, group H r w s = ∑ t, w t := by
  unfold group
  rw [sum_comm]
  simp only [← sum_smul,total,one_smul]

def inside (H : E → Finset V) (t : Finset V) := Finset.univ.filter (fun i => H i ⊆ t)

variable {k : E → X → ℝ} {b d : ℝ}
open Probe

theorem subgraph (hs : ∀ i, Safe (k i)) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ t, ∃ u, Safe u ∧ w t = edgeSet k (inside H t) * u)
    (s : Finset E) : ∃ u, Safe u ∧ group H r w s = edgeSet k s * u := by
  choose g hg heq using he
  let u (t : Finset V) (x : X) :=
    lottery H r t s * (edgeSet k (inside H t \ s) x * g t x)
  refine ⟨fun x => ∑ t, u t x,Safe.fsum _ (fun t _ =>
      ((Safe.prod _ (fun i _ => hs i)).mul (hg t)).scale (nn hr hr' _ _)),?_⟩
  funext x
  rw [group,Finset.sum_apply,Pi.mul_apply,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,u,heq,Pi.mul_apply]
  by_cases h : lottery H r t s = 0
  · simp [h]
  have hu : s ⊆ inside H t := fun i hi => mem_filter.mpr ⟨mem_univ _,support h hi⟩
  have eq : edgeSet k (inside H t) x = edgeSet k (inside H t \ s) x * edgeSet k s x :=
    (prod_sdiff hu).symm
  rw [eq]
  ring

theorem comparison (P : Probe X) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hz : ∀ v, (incident H v).card ≤ z) (hc : ∀ i, (H i).card ≤ 2)
    (hk : ∀ i x, 0 < k i x) (ht : ∀ i, Twin (k i)) (hs : ∀ i, Safe (k i))
    (hb : ∀ i x, k i x ≤ b) (hd : 0 ≤ d) (had : 8*r*b ≤ d)
    (hn : ∀ t, 0 ≤ P.z (w t)) (hw : Odds.high (fun t => P.z (w t)) (r^z))
    (he : ∀ t, ∃ u, Safe u ∧ w t = edgeSet k (inside H t) * u) :
    P.z (∑ t, w t) * P.n (diluted k d) ≤ P.z (diluted k d) * P.n (∑ t, w t) := by
  have eq : (fun s => P.z (group H r w s)) = pushed H r (fun t => P.z (w t)) := by
    funext s
    simp only [group,pushed,map_sum,map_smul,smul_eq_mul,mul_comm (lottery H r _ _)]
  have h1 : r ≤ 1 := by linarith
  rw [← groups H r w]
  refine P.anneal hk ht hs hb (by positivity) hd had ?_ ?_ (subgraph hs hr h1 he)
  · intro s
    rw [congrFun eq s]
    exact sum_nonneg fun t _ => mul_nonneg (hn t) (nn hr h1 t s)
  rw [eq]
  exact retained hr hr' hz hc hn hw

end Thin

theorem bessel_comparison {V E X : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [AddCommGroup X] [Fintype X] (P : Probe X) {H : E → Finset V}
    {z : ℕ} (hz : ∀ v, (Thin.incident H v).card ≤ z) (hc : ∀ i, (H i).card ≤ 2)
    (χ : E → Ch X) {t l a r : ℝ} (ht : 0 < t) (hl : 0 < l) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (had : 8*r*Real.exp (2*t) ≤ a*Bessel.I t 0)
    {w : Finset V → X → ℝ} (hn : ∀ s, 0 ≤ P.z (w s))
    (hw : Odds.high (fun s => P.z (w s)) (r^z))
    (he : ∀ s, ∃ u, Safe u ∧ w s =
      Probe.edgeSet (fun i => bond (Bessel.core t l) (χ i)) (Thin.inside H s) * u) :
    let m := fun x => ∏ i, bond (Bessel.blend t l a) (χ i) x
    P.z (∑ s, w s) * P.n m ≤ P.z m * P.n (∑ s, w s) := by
  have f := Ferro.core ht hl
  have hh (i) (x : X) : bond (Bessel.core t l) (χ i) x ≤ Real.exp (2*t) := by
    refine (le_abs_self _).trans ((bond_le f.wt f.sym _ _).trans ?_)
    exact hasSum_le (Bessel.core_bound ht hl) f.wt.sum.hasSum (Bessel.total ht)
  have h := Thin.comparison P hr hr' hz hc (fun i => f.full (χ i)) (fun i => f.twice (χ i))
    (fun i => f.safe (χ i)) hh (mul_nonneg ha (Bessel.pos ht _).le) had hn hw he
  unfold Probe.diluted at h
  simpa only [bond_blend ht hl] using h

end Phase
end Ohmic
