module

public import Ohmic.Scalars
public import Ohmic.BoseLaw
public import Ohmic.Superfluid

/-! A single interval of repulsive costs. All observables use the physical initial-state trace. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

def microscopic (m : Matter) : Prop :=
  singleWell m ∧
  Bath.ohmic m.alpha m.w Set.univ = ENNReal.ofReal (2*m.alpha*m.w) ∧
  (∀ i j, bareSite m (i+1) (j+1) + bareSite m i j - bareSite m (i+1) j -
    bareSite m i (j+1) = m.d.U - 4*m.alpha*m.w) ∧
  ∀ (k : ℕ) (u : Fin k → ℝ) (i : Minima), action m u (fromStart 0 i) = 0

def phase (m : Matter) (a η r b C : ℝ) : Prop :=
  microscopic m ∧ (∀ n, law (planeB n) (planeA n) m) ∧ (∀ n, law (solidB n) (solidA n) m) ∧
  (∀ n (x y : Site n), x ≠ y →
    pairCorr (planeB n) (planeA n) m x y ∈ Set.Icc (a*(1+(R (y-x):ℝ))^(-η)) ((1+(R (y-x):ℝ))^(-r)) ∧
    ∀ s, singleCorr (planeB n) (planeA n) m s x y ∈ Set.Icc 0 ((1/2:ℝ)^distance coord x y)) ∧
  (∀ n (x y : Cube.Vertex n), x ≠ y →
    1/2 ≤ pairCorr (solidB n) (solidA n) m x y ∧ ∀ s, singleCorr (solidB n) (solidA n) m s x y ∈ Set.Icc 0 ((1/2:ℝ)^distance xyz x y)) ∧
  (∀ x : ∀ n, Site n, Tendsto (fun n => offMean (pairCorr (planeB n) (planeA n) m) (x n)) atTop (𝓝 0)) ∧
  (∀ n (x : Cube.Vertex n), ((QXY.side n:ℝ)^3-1)/(2*(QXY.side n:ℝ)^3) ≤
    offMean (pairCorr (solidB n) (solidA n) m) x) ∧
  (∀ n i, flow (planeB n) (planeA n) m n 2 (Planar.crossing n i) b C) ∧
  (∀ n i, flow (solidB n) (solidA n) m n 3 (seam3 n i) b C) ∧
  (∀ i : ℕ → Bool, Tendsto (fun n => modulus (planeB n) (planeA n) m n false (Planar.crossing n (i n))) atTop (𝓝 0)) ∧
  (∀ i : ℕ → Cube.Axis, Tendsto (fun n => modulus (solidB n) (solidA n) m n false (seam3 n (i n))) atTop (𝓝 0))

def planeRow (m : Matter) (n : ℕ) (x : Site n) :=
  ∑ y, if y=x then 0 else pairCorr (planeB n) (planeA n) m x y
def rowOrder (m : Matter) (a η : ℝ) : Prop :=
  (∀ n (x : Site n), ((QXY.side n:ℝ)^2-1)*(a*(QXY.side n:ℝ)^(-η)) ≤ planeRow m n x) ∧
  (∀ x : ∀ n, Site n, Tendsto (fun n => planeRow m n (x n)) atTop atTop)

theorem phase_of {m : Matter} {a η r b C : ℝ} (h : ordered m a η r b C) :
    phase m a η r b C := by
  obtain ⟨hs,h₂,h₃,hm₂,hm₃,hf₂,hf₃,he₂,he₃⟩ := h
  have hm := hs.1
  have hp (n : ℕ) : pairCorr (planeB n) (planeA n) m = pair2 m :=
    funext fun x => funext fun y => pair_eq _ _ (plane_wires n) hm x y
  have hv (n : ℕ) : pairCorr (solidB n) (solidA n) m = pair3 m :=
    funext fun x => funext fun y => pair_eq _ _ (solid_wires n) hm x y
  unfold phase
  simp only [hp,hv,fun n => single_eq _ _ (plane_wires n) hm,fun n => single_eq _ _ (solid_wires n) hm,
    fun n => modulus_eq _ _ (plane_wires n) hm,fun n => modulus_eq _ _ (solid_wires n) hm]
  have hα := (m.physical_parameters hm).2.1
  have hμ : microscopic m := ⟨hs,Bath.ohmic_mass hα.le hm.low,bare_cross m,fun _ => static m⟩
  exact ⟨hμ,fun n => well_defined _ _ (plane_wires n) hm,fun n => well_defined _ _ (solid_wires n) hm,
    h₂,h₃,hm₂,hm₃,fun n i => flow_of _ _ (plane_wires n) hm (hf₂ n i),
    fun n i => flow_of _ _ (solid_wires n) hm (hf₃ n i),he₂,he₃⟩

theorem superfluid :
    ∃ (m : Matter) (a η r b C : ℝ), 0 < m.d.U ∧ 0 < a ∧ 0 < η ∧ 0 < r ∧ 0 < b ∧
      0 < C ∧ ∀ U : ℝ, 0 < U → U ≤ m.d.U → phase (m.withU U) a η r b C := by
  obtain ⟨m,a,η,r,b,C,hU,ha,hη,hr,hb,hC,h⟩ := Dyson.superfluid
  exact ⟨m,a,η,r,b,C,hU,ha,hη,hr,hb,hC,fun U hu he => phase_of (h U hu he)⟩

end Micro

end Clock.Dyson

end Phase
end Ohmic
