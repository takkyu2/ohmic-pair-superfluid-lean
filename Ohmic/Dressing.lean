module

public import Ohmic.Joint

/-! Distribute arbitrary positive edge weights between the two readers of a clock. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {ρ : E → Ω → ℝ} {v : V}

def touching (H : E → Finset V) (S : Finset V) := S.biUnion (Thin.incident H)

def dens (ρ : E → Ω → ℝ) (s : Finset E) (x : E → Ω) := ∏ e ∈ s, ρ e (x e)

def dress (H : E → Finset V) (ρ : E → Ω → ℝ) (F : V → (E → Ω) → ℝ)
    (v : V) (x : E → Ω) := Real.sqrt (dens ρ (Thin.incident H v) x) * F v x

omit [Fintype E] [DecidableEq E] in
theorem dens_nn (h : ∀ e y, 0 ≤ ρ e y) (s : Finset E) (x : E → Ω) : 0 ≤ dens ρ s x :=
  prod_nonneg fun e _ => h e _

omit [Fintype E] [DecidableEq E] in
theorem dens_uses (ρ : E → Ω → ℝ) (s : Finset E) : Uses s (dens ρ s) :=
  fun _ _ he => prod_congr rfl fun e h => congrArg (ρ e) (he e h)

omit [DecidableEq E] in
theorem dress_uses {F : V → (E → Ω) → ℝ} (hf : ∀ i, Uses (Thin.incident H i) (F i)) (v : V) :
    Uses (Thin.incident H v) (dress H ρ F v) :=
  fun x y he => congrArg₂ (· * ·) (congrArg _ (dens_uses ρ _ x y he)) (hf v _ _ he)

omit [DecidableEq E] in
theorem dress_sq (h : ∀ e y, 0 ≤ ρ e y) (F : V → (E → Ω) → ℝ) (v : V) (x : E → Ω) :
    dress H ρ F v x ^ 2 = dens ρ (Thin.incident H v) x * F v x ^ 2 := by
  rw [dress,mul_pow,Real.sq_sqrt (dens_nn h _ _)]

omit [DecidableEq E] in
theorem distribute {R : Type} [CommMonoid R] (H : E → Finset V) (s : Finset V) (f : E → R) :
    (∏ i ∈ s, ∏ e ∈ Thin.incident H i, f e) = ∏ e, f e ^ (s ∩ H e).card := by
  simp only [Thin.incident,prod_filter]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun e _ => by rw [← prod_filter,filter_mem_eq_inter,prod_const]

omit [DecidableEq E] in
theorem distribute_all [Fintype V] {R : Type} [CommMonoid R]
    (hc : ∀ e, (H e).card = 2) (f : E → R) :
    (∏ i, ∏ e ∈ Thin.incident H i, f e) = ∏ e, f e ^ 2 := by simp [distribute,hc]

theorem mem_touch {e : E} {s : Finset V} :
    e ∈ touching H s ↔ (s ∩ H e).Nonempty := by
  simp [touching,Thin.incident,Finset.Nonempty]

theorem side_sub (H : E → Finset V) (v : V) :
    Thin.incident H v ⊆ touching H (ball H v) := by
  intro e he
  exact mem_biUnion.mpr ⟨v,in_ball ..,he⟩

/-- In a simple lattice without triangles, the only edges internal to a
closed star are precisely those through its center. -/
def NoTriangle (H : E → Finset V) :=
  ∀ v e, e ∉ Thin.incident H v → (ball H v ∩ H e).card ≤ 1

def border (H : E → Finset V) (v : V) := touching H (ball H v) \ Thin.incident H v

theorem border_disjoint (H : E → Finset V) (v : V) :
    Disjoint (border H v) (Thin.incident H v) :=
  disjoint_left.mpr fun _ he => (mem_sdiff.mp he).2

theorem border_cover (ρ : E → Ω → ℝ) (H : E → Finset V) (v : V) (x : E → Ω) :
    dens ρ (border H v) x * dens ρ (Thin.incident H v) x = dens ρ (touching H (ball H v)) x :=
  prod_sdiff (side_sub H v)

theorem star_scale (hc : ∀ e, (H e).card = 2) (ht : NoTriangle H)
    (hρ : ∀ e y, 0 ≤ ρ e y) (v : V) (x : E → Ω) :
    (∏ i ∈ ball H v, Real.sqrt (dens ρ (Thin.incident H i) x)) =
      dens ρ (Thin.incident H v) x * Real.sqrt (dens ρ (border H v) x) := by
  have hs (s : Finset E) : Real.sqrt (dens ρ s x) = ∏ e ∈ s, Real.sqrt (ρ e (x e)) :=
    Real.sqrt_prod _ (fun e _ => hρ e _)
  simp only [hs,distribute]
  rw [dens]
  rw [show (∏ e ∈ Thin.incident H v, ρ e (x e)) =
    ∏ e, if e ∈ Thin.incident H v then ρ e (x e) else 1 by rw [← prod_filter]; simp,
    show (∏ e ∈ border H v, Real.sqrt (ρ e (x e))) =
    ∏ e, if e ∈ border H v then Real.sqrt (ρ e (x e)) else 1 by rw [← prod_filter]; simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ Thin.incident H v
  · have hs : H e ⊆ ball H v := fun _ hh => side (mem_filter.mp he).2 hh
    rw [inter_eq_right.mpr hs,hc,Real.sq_sqrt (hρ _ _),ite_eq_left he,
      ite_eq_right (disjoint_right.mp (border_disjoint H v) he),mul_one]
  rw [ite_eq_right he,one_mul]
  by_cases hx : e ∈ touching H (ball H v)
  · have h := card_pos.mpr (mem_touch.mp hx)
    have hh := ht v e he
    rw [ite_eq_left (show e ∈ border H v from mem_sdiff.mpr ⟨hx,he⟩),
      show (ball H v ∩ H e).card = 1 by omega,pow_one]
  have hh : ball H v ∩ H e = ∅ := not_nonempty_iff_eq_empty.mp (mt mem_touch.mpr hx)
  rw [hh,card_empty,pow_zero,ite_eq_right (show e ∉ border H v from fun h => hx (Finset.mem_sdiff.mp h).1)]

end Tensor

end Phase
end Ohmic
