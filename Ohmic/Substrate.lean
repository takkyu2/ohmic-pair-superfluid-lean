module

public import Ohmic.Exchange

/-! Complex activity expansion around a reference which can have exact zeros. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

open Clock

variable {E V Ω : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] {p : E → Ω → ℂ} {R : V → (E → Ω) → ℝ}
    {H : E → Finset V} {g : Ω → ℝ}

def NormalAt (p : E → Ω → ℂ) (g : Ω → ℝ) :=
  ∀ e, ∑ z, p e z * (g z : ℂ) ^ 2 = 1

def ref (H : E → Finset V) (g : Ω → ℝ) (i : V) (x : E → Ω) : ℂ :=
  Clock.center (Thin.incident H i) g x

def liftSite (R : V → (E → Ω) → ℝ) (i : V) (x : E → Ω) : ℂ := R i x

def variation (H : E → Finset V) (g : Ω → ℝ) (R : V → (E → Ω) → ℝ) :=
  liftSite R - ref H g

def activity (H : E → Finset V) (g : Ω → ℝ) (p : E → Ω → ℂ) (R : V → (E → Ω) → ℝ) :=
  block p (ref H g) (variation H g R)

omit [Fintype V] [Fintype Ω] [DecidableEq E] in
theorem ref_uses (H : E → Finset V) (g : Ω → ℝ) (i : V) : Uses (Thin.incident H i) (ref H g i) :=
  fun x y h => congrArg Complex.ofReal (center_uses _ g x y h)

omit [Fintype V] [Fintype Ω] [DecidableEq E] in
theorem variation_uses (hr : ∀ i, Uses (Thin.incident H i) (R i))
    (g : Ω → ℝ) (i : V) : Uses (Thin.incident H i) (variation H g R i) :=
  fun x y h => congrArg₂ (· - ·) (congrArg Complex.ofReal (hr i x y h)) (ref_uses H g i x y h)

omit [Fintype V] [Fintype Ω] in
theorem ref_swap (H : E → Finset V) (g : Ω → ℝ) (i : V) (s : Finset E) (x y : E → Ω) :
    ref H g i (mix s x y) * ref H g i (mix s y x) = ref H g i x * ref H g i y := by
  simp only [ref,Clock.center,Complex.ofReal_prod,← prod_mul_distrib]
  exact prod_congr rfl fun e _ => by by_cases h : e ∈ s <;> simp [mix,h,mul_comm]

theorem normalized (hc : ∀ e, (H e).card = 2) (hp : NormalAt p g) :
    moment p (ref H g) univ = 1 := by
  simp only [moment,eval,ref,Clock.center,Complex.ofReal_prod,distribute_all hc,
    weight,← prod_mul_distrib,← Fintype.prod_sum (fun e z => p e z * (g z : ℂ)^2)]
  exact prod_eq_one fun i _ => hp i

theorem ref_sparse (hc : ∀ e, (H e).card = 2) (hz : ∀ i, (Thin.incident H i).card ≤ 6)
    (hp : NormalAt p g) (hr : ∀ i, Uses (Thin.incident H i) (R i))
    (hs : ∀ S, ‖activity H g p R S‖ ≤ LocalSum.budget ^ S.card) :
    LocalSum.Sparse (near H) (activity H g p R) :=
  ⟨fun v => (near_bound (fun e => (hc e).le) v).trans (hz v),
    block_unit (normalized hc hp),hs,fun _ _ => block_factor (ref_swap H g) (ref_uses H g)
      (variation_uses hr g) (normalized hc hp)⟩

theorem ref_real (H : E → Finset V) (rev : Ω ≃ Ω)
    (hp : ∀ e z, p e (rev z) = star (p e z)) (hg : ∀ z, g (rev z) = g z)
    (hr : ∀ i x, R i (rev ∘ x) = R i x) : LocalSum.RealOn (activity H g p R) := by
  intro S
  apply polarity (F:=selectSite (ref H g) (variation H g R) S) rev hp _ univ
  intro i x
  by_cases hi : i ∈ S <;> simp [hi,selectSite,variation,liftSite,ref,Clock.center,Function.comp_apply,hr,hg]

theorem ref_expand (H : E → Finset V) (g : Ω → ℝ) (p : E → Ω → ℂ)
    (R : V → (E → Ω) → ℝ) :
    LocalSum.z (activity H g p R) univ = moment p (liftSite R) univ := by
  rw [LocalSum.z_eq]
  simp only [activity,block,moment,eval]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  have he (S : Finset V) :
      (∏ i, selectSite (ref H g) (variation H g R) S i x) =
        (∏ i ∈ S, variation H g R i x) * ∏ i ∈ univ \ S, ref H g i x := by
    rw [← Finset.prod_sdiff (s₁:=S) (subset_univ S),mul_comm]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => ite_eq_left hi)
      (prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
  simp only [he]
  rw [← prod_add (fun i => variation H g R i x) (fun i => ref H g i x) univ]
  simp only [variation,Pi.sub_apply,sub_add_cancel]

end Tensor

end Phase
end Ohmic
