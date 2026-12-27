module

public import Ohmic.Paint

/-! Peel both good half-edges at fixed auxiliary markings. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor Function

variable {E V Ω I : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype Ω] [Nonempty Ω] {b n : ℕ} {ε : ℝ} {d : Device Ω b n}
    {H : E → Finset V} {Q : V → (E → Ω) → ℝ} {U : Finset V} {e : E}

def exchange (e : E) : ((E → Ω) × Ω) ≃ ((E → Ω) × Ω) where
  toFun z := (update z.1 e z.2,z.1 e)
  invFun z := (update z.1 e z.2,z.1 e)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem sum_update (e : E) {f g : (E → Ω) → ℂ}
    (h : ∀ y, ∑ z, f (update y e z) = ∑ z, g (update y e z)) :
    ∑ y, f y = ∑ y, g y := by
  have he (u : (E → Ω) → ℂ) :
      ∑ y, ∑ z, u (update y e z) = (Fintype.card Ω : ℂ) * ∑ y, u y := by
    have hh := (exchange e).sum_comp (fun z : (E → Ω) × Ω => u z.1)
    simpa only [Fintype.sum_prod_type,exchange,Equiv.coe_fn_mk,sum_const,
      nsmul_eq_mul,card_univ,← mul_sum] using hh
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card Ω : ℂ) ≠ 0)
  rw [← he,← he]
  exact sum_congr rfl fun y _ => h y

omit [Fintype E] [Fintype Ω] [Nonempty Ω] in
theorem gate_update (s : Finset E) (he : e ∈ s) (g : Ω → ℝ) (σ : Ω → Finset I) (η : ℝ)
    (y : E → Ω) :
    ∃ f : Finset I → ℝ, ∀ z, gate s g σ η (update y e z) = g z * f (σ z) := by
  refine ⟨fun a => η * (∏ i ∈ s.erase e, g (y i)) *
    bit (clear s id (update (σ ∘ y) e a)), fun z => ?_⟩
  have h : σ ∘ update y e z = update (σ ∘ y) e (σ z) := by
    funext i
    by_cases hi : i = e <;> simp [hi]
  have h' : clear s σ (update y e z) = clear s id (update (σ ∘ y) e (σ z)) := by
    rw [← h]
    rfl
  have h₁ : (∏ i ∈ s.erase e, g (update y e z i)) = ∏ i ∈ s.erase e, g (y i) :=
    prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
  rw [gate,Clock.center,← mul_prod_erase _ _ he,h',h₁,update_self]
  ring

omit [Fintype V] [Fintype Ω] [Nonempty Ω] in
theorem label_update (d : Device Ω b n) (h : H e ⊆ U)
    (hr : ∀ i, Uses (Thin.incident H i) (Q i)) (ε : ℝ) (y : E → Ω) (i : V) :
    ∃ f : Finset (Fin (bins b)) → ℝ, ∀ z, label (d.lower H) Q ε U i (update y e z) =
      (if i ∈ H e then d.g z else 1) * f (d.binsAt z) := by
  by_cases hi : i ∈ H e
  · obtain ⟨f,hf⟩ := gate_update (Thin.incident H i)
      (mem_filter.mpr ⟨mem_univ _,hi⟩) d.g d.binsAt d.η y
    exact ⟨f,fun z => by rw [label,ite_eq_left (h hi),ite_eq_left hi]; exact hf z⟩
  refine ⟨fun _ => label (d.lower H) Q ε U i y, fun z => ?_⟩
  have he (a : E) (ha : a ∈ Thin.incident H i) : update y e z a = y a :=
    update_of_ne (show a ≠ e from fun he' => hi (he' ▸ (mem_filter.mp ha).2)) ..
  simp only [ite_eq_right hi,one_mul,label,Device.lower,hr i _ _ he,
    gate_uses (Thin.incident H i) d.g d.binsAt d.η _ _ he]

omit [Fintype Ω] [Nonempty Ω] in
theorem peel (d : Device Ω b n) (hc : (H e).card = 2) (h : H e ⊆ U)
    (hr : ∀ i, Uses (Thin.incident H i) (Q i)) (ε : ℝ) (y : E → Ω) :
    ∃ f : Finset (Fin (bins b)) → ℂ, ∀ z,
      (∏ i, liftSite (label (d.lower H) Q ε U) i (update y e z)) =
      (d.g z : ℂ)^2 * f (d.binsAt z) := by
  choose f hf using label_update d h hr ε y
  refine ⟨fun a => ↑(∏ i, f i a), fun z => ?_⟩
  simp only [liftSite,hf,← Complex.ofReal_prod,prod_mul_distrib,← prod_filter,
    show univ.filter (· ∈ H e) = H e by ext; simp,prod_const,hc,Complex.ofReal_mul,Complex.ofReal_pow]

end Clock

end Phase
end Ohmic
