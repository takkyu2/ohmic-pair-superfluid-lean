module

public import Ohmic.HotSum

/-! Ratios for changing one site in a real nonnegative clock ensemble. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

variable [Fintype V] [Fintype Ω]

def part (p : Ω → ℝ) (R : V → (E → Ω) → ℝ) := ∑ x, stateWeight p R x

theorem part_eq (H : E → Finset V) (N : Ω → ℕ) (p : Ω → ℝ) (R : V → (E → Ω) → ℝ) :
    part p R = (LocalSum.z (activity H (rest N) (realLift E p) R) univ).re := by
  rw [ref_expand]
  simp only [part,stateWeight,Tensor.moment,Tensor.eval,Tensor.weight,liftSite,realLift,
    ← Complex.ofReal_prod,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]

omit [DecidableEq E] [Fintype Ω] in
theorem state_nn {C : ℝ} (hp : ∀ u, 0 ≤ p u) (h : Modest H N C R) (x : E → Ω) :
    0 ≤ stateWeight p R x :=
  mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => h.nn _ _)

theorem Small.compare (h : Small H N p) (hr : Modest H N 128 R) (hq : Modest H N 128 Q)
    {v : V} (heq : ∀ i, i ≠ v → R i = Q i) :
    part p R ≤ 2 * part p Q := by
  have ht (G : V → (E → Ω) → ℝ) :
      LocalSum.RealOn (activity H (rest N) (realLift E p) G) :=
    ref_real H (Equiv.refl Ω) (fun _ _ => by simp [realLift]) (fun _ => rfl) (fun _ _ => rfl)
  rw [part_eq H N,part_eq H N p Q]
  refine LocalSum.ratio (x:=v) (h.sparse hr) (ht _) (h.sparse hq) (ht _) ?_ _
  intro S hs
  have hh : selectSite (ref H (rest N)) (variation H (rest N) R) S =
      selectSite (ref H (rest N)) (variation H (rest N) Q) S := by
    funext i x
    by_cases hi : i ∈ S
    · simp [selectSite,variation,liftSite,hi,heq i (fun h' => hs (h' ▸ hi))]
    simp [selectSite,hi]
  simp only [activity,Tensor.block,hh]

end Ohmic.Phase.Clock.Dyson.Hot
