module

public import Ohmic.Power2

/-! Reindex the comparison currents and give both power laws uniformly in the two endpoints. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E]
    {n : ℕ} {m : Matter} {c : Scheme m} {q ρ r : ℝ}

theorem source_map (w : ℤ → ℝ) (A : E → V → ℤ) (σ : E ≃ E) (τ : V ≃ V)
    (ha : ∀ e i, A (σ e) (τ i) = A e i) (u v : V → ℤ) (hv : ∀ i, v (τ i) = u i) :
    atCharge (currents w) (net A) v = atCharge (currents w) (net A) u := by
  let f := σ.arrowCongr (Equiv.refl ℤ)
  rw [atCharge,atCharge,← f.tsum_eq]
  refine tsum_congr fun j => ?_
  have he (e) : f j (σ e) = j e := by simp [f]
  have hp : currents w (f j) = currents w j := by
    rw [currents,← σ.prod_comp]
    simp only [he,currents]
  have ht (i) : (net A (f j) + v) (τ i) = (net A j + u) i := by
    rw [Pi.add_apply,net,← σ.sum_comp]
    simp only [he,ha,hv,net,Pi.add_apply]
  have hz : net A (f j) + v = 0 ↔ net A j + u = 0 := by
    constructor
    · intro h
      exact funext fun i => by rw [← ht,h]; rfl
    intro h
    funext i
    obtain ⟨y,rfl⟩ := τ.surjective i
    rw [ht,h]
    rfl
  rw [hp,hz]

theorem translated_corr (w : ℤ → ℝ) (x y : Site n) :
    corr w (planeA n) (dip x y) = corr w (planeA n) (dip 0 (y-x)) := by
  let τ := Equiv.addRight x
  let σ := τ.prodCongr (Equiv.refl Bool)
  have ha (e : Bond n) (i : Site n) : planeA n (σ e) (τ i) = planeA n e i := by
    have ht : tip (σ e) = tip e + x := add_right_comm _ _ _
    simp [planeA,flowCharge,Planar.steps,dip,ht,show (σ e).1 = e.1+x from rfl,τ]
    rfl
  have hv (i : Site n) : dip x y (τ i) = dip 0 (y-x) i := by
    simp [dip,τ,show i = y-x ↔ i+x = y from eq_sub_iff_add_eq]
    rfl
  rw [corr,corr,source_map _ _ σ τ ha _ _ hv,
    source_map _ _ σ τ ha (-(dip 0 (y-x))) (-(dip x y)) (fun i => congrArg Neg.neg (hv i))]

theorem square_lower (hc : c.works q) (x y : Site n) (h : x ≠ y) :
    lowerCurve (R (y-x)) ≤ pair2 m x y := by
  refine le_trans ?_ (compare_pair hc (plane_wires n) (dip x y))
  rw [translated_corr,le_div_iff₀ (partition_pos c.s.wt (c.s.heavy _) (planeA n))]
  exact Planar.plane_lower c.s.good _ (sub_ne_zero.mpr h.symm)

theorem square_pair (hc : c.works q) (hb : Budget c ρ r) (x y : Site n) (h : x ≠ y) :
    pair2 m x y ∈ Set.Icc (lowerCurve (R (y-x))) (upperCurve r (R (y-x))) :=
  ⟨square_lower hc x y h,pair_power hc hb x y⟩

end Clock.Dyson

end Phase
end Ohmic
