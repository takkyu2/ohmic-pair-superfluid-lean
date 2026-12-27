module

public import Ohmic.HotLimit
public import Ohmic.HotRows

/-! A simultaneous disordered regime for both lattices and both twists. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

open Micro
@[local instance 2100] theorem side_ne (n : ℕ) : NeZero (n + 4) := inferInstance
def disordered (m : Matter) : Prop :=
  (∀ n, law (planeB n) (planeA n) m) ∧ (∀ n, law (solidB n) (solidA n) m) ∧
  (∀ n (x y : Site n),
    let I := Set.Icc 0 (4 * (1/2:ℝ)^distance coord x y)
    pairCorr (planeB n) (planeA n) m x y ∈ I ∧ ∀ s, singleCorr (planeB n) (planeA n) m s x y ∈ I) ∧
  (∀ n (x y : Cube.Vertex n),
    let I := Set.Icc 0 (4 * (1/2:ℝ)^distance xyz x y)
    pairCorr (solidB n) (solidA n) m x y ∈ I ∧ ∀ s, singleCorr (solidB n) (solidA n) m s x y ∈ I) ∧
  (∀ n (x : Site n), planeRow m n x ≤ 36) ∧
  (∀ n (x : Cube.Vertex n), (∑ y, if y=x then 0 else pairCorr (solidB n) (solidA n) m x y) ≤ 108) ∧
  (∀ n i, twist (planeB n) (planeA n) m n (Planar.crossing n i) ∧ ∀ s,
    modulus (planeB n) (planeA n) m n s (Planar.crossing n i) ∈ Set.Icc 0 (2*rateBox 6 n)) ∧
  (∀ n i, twist (solidB n) (solidA n) m n (seam3 n i) ∧ ∀ s,
    modulus (solidB n) (solidA n) m n s (seam3 n i) ∈ Set.Icc 0 (2*rateBox 8 n)) ∧
  (∀ s (i : ℕ → Bool), Tendsto (fun n => modulus (planeB n) (planeA n) m n s (Planar.crossing n (i n))) atTop (𝓝 0)) ∧
  (∀ s (i : ℕ → Cube.Axis), Tendsto (fun n => modulus (solidB n) (solidA n) m n s (seam3 n (i n))) atTop (𝓝 0))

theorem vanishes {k : ℕ} {f : ℕ → ℝ} (h : ∀ n, f n ∈ Set.Icc 0 (2 * rateBox k n)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (rate_zero k).const_mul 2 : Tendsto (fun n => 2 * rateBox k n) atTop (𝓝 0))
    (fun n => (h n).1) (fun n => (h n).2)

theorem disorder {m : Matter} (h : warm m) : disordered m := by
  have h₂ (n : ℕ) (i s : Bool) : modulus (planeB n) (planeA n) m n s
      (Planar.crossing n i) ∈ Set.Icc 0 (2*rateBox 6 n) :=
    hot_bound h (plane_wires n) ((plane_axes n).no_cross i) ((plane_axes n).cross i) s (card_site n)
  have h₃ (n : ℕ) (i : Cube.Axis) (s : Bool) : modulus (solidB n) (solidA n) m n s
      (seam3 n i) ∈ Set.Icc 0 (2*rateBox 8 n) :=
    hot_bound h (solid_wires n) ((solid_axes n).no_cross i) ((solid_axes n).cross i) s (size3 n)
  refine ⟨fun n => well_defined _ _ (plane_wires n) h.1,fun n => well_defined _ _ (solid_wires n) h.1,
    ?_,?_,fun _ => row2 h, fun _ => row3 h,
    fun n i => ⟨curvature _ _ (plane_wires n) h.1 _ _,h₂ n i⟩,
    fun n i => ⟨curvature _ _ (solid_wires n) h.1 _ _,h₃ n i⟩,
    fun s i => vanishes (fun n => h₂ n (i n) s),fun s i => vanishes (fun n => h₃ n (i n) s)⟩
  · intro n x y
    have hd : distance coord x x + distance coord x y ≤ distance coord x y := by rw [distance_self,zero_add]
    exact ⟨decay h (plane_wires n) (pair_test x y) ((plane_axes n).hop x) hd,
      fun s => decay h (plane_wires n) (one_test x y s) ((plane_axes n).hop x) hd⟩
  intro n x y
  have hd : distance xyz x x + distance xyz x y ≤ distance xyz x y := by rw [distance_self,zero_add]
  exact ⟨decay h (solid_wires n) (pair_test x y) ((solid_axes n).hop x) hd,
    fun s => decay h (solid_wires n) (one_test x y s) ((solid_axes n).hop x) hd⟩

end Ohmic.Phase.Clock.Dyson.Hot
