module

public import Ohmic.Tariff

/-! The occupation bracket for the physical Bose weight and the complete compensated bath. -/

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

variable {b n : ℕ} [NeZero b] {E V : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {S : Finset (Fin (bins b))} {H : E → Finset V} {A : E → V → ℤ}
    {p : Recipe} {w W C J T η θ r : ℝ} {d : Well}

/-- The site's contribution read on the auxiliary edge register. -/
def Recipe.observe (p : Recipe) (S : Finset (Fin (bins b))) (d : Well)
    (H : E → Finset V) (A : E → V → ℤ) (w C : ℝ) (i : V) (x : E → Hidden b n) :=
  d.physical H A w C i (p.reveal S ∘ x)

namespace Recipe

omit [DecidableEq E] in
theorem observe_rev (p : Recipe) (S : Finset (Fin (bins b))) (d : Well)
    (H : E → Finset V) (A : E → V → ℤ) (w C : ℝ) (i : V) (x : E → Hidden b n) :
    p.observe S d H A w C i (backwards b n ∘ x) = p.observe S d H A w C i x := by
  have hh : p.reveal S ∘ backwards b n ∘ x = back ∘ p.reveal S ∘ x := by
    funext e
    exact p.reveal_undo S _
  rw [observe,observe,hh,d.physical_rev]

namespace Ready

variable (h : p.Ready b n J T w r η θ) (hd : d.Window (holeRange (2*p.K+1)) p.v η)
    (hs : S.card = p.K) (hw : Wires H A) (u : Tariff p W) (hn : 0 < n)
    (cover : C^2/(1-w) ≤ strong b^2/(1-W))

include h hs hw u cover

omit [DecidableEq E] in
theorem budget {i : V} {x : E → Hidden b n}
    (ha : ∀ e ∈ Thin.incident H i, p.accepts (x e).2.2)
    (hc : clear (Thin.incident H i) (fun z : Hidden b n => rotating S z.2.1) x) :
    center (Thin.incident H i) (fun z : Hidden b n => p.amplitude b z.2.2) x ≤
      Well.factors (Thin.incident H i) p.v (p.reveal S ∘ x) *
        bath A w C (instant (bins b) n) i (p.reveal S ∘ x) := by
  refine le_trans (prod_le_prod₀ (fun e _ => h.valid.amplitude_nn _) fun e _ =>
    h.valid.pay_reveal S (x e)) ?_
  simp only [pay,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (u.absorbed cover hs hw h.warm.low h.warm.high ha hc)
    (Well.factors_nn _ h.valid.discount.le _)

include hd hn

theorem lower (i : V) (x : E → Hidden b n) :
    (p.machine S n J η θ).lower H i x ≤ p.observe S d H A w C i x := by
  have h₀ : 0 ≤ p.observe S d H A w C i x := Well.physical_nn hd.proper _ _ _ _ _ _
  simp only [Device.lower,machine,gate]
  by_cases hc : clear (Thin.incident H i) (fun z : Hidden b n => rotating S z.2.1) x
  · rw [bit_true hc,mul_one]
    by_cases ha : ∀ e ∈ Thin.incident H i, p.accepts (x e).2.2
    · refine (mul_le_mul_of_nonneg_left (h.budget hs hw u cover ha hc) h.retained).trans ?_
      rw [← mul_assoc,observe,Well.physical]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact Well.particles_lower hd h.below (fun ht =>
        holes_max hw (fun e he => p.reveal_close S (ha e he)) hn ht)
    push Not at ha
    obtain ⟨e,he,hne⟩ := ha
    have hz : p.amplitude b (x e).2.2 = 0 :=
      le_antisymm (le_of_not_gt fun hp => hne (support hp)) (h.valid.amplitude_nn _)
    rw [center,prod_eq_zero he hz,mul_zero]
    exact h₀
  rw [bit_false hc,mul_zero]
  exact h₀

theorem bracket (power : strong b ≤ C) :
    Bracket (p.machine S n J η θ) H A w (instant (bins b) n) (p.observe S d H A w C) := by
  refine ⟨fun i x y hxy => ?_,h.lower hd hs hw u hn cover,fun i x => ?_⟩
  · exact d.uses_physical hw.link _ _ i (p.reveal S ∘ x) (p.reveal S ∘ y)
      (fun e he => congrArg _ (hxy e he))
  refine (Well.physical_le hd.proper H A w C i (p.reveal S ∘ x)).trans ?_
  change bath A w C _ _ _ ≤ bath A w (strong b) _ i (p.reveal S ∘ x)
  rw [bath,bath,Real.exp_le_exp,neg_le_neg_iff,action,action]
  apply mul_le_mul_of_nonneg_right
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (strong_pos (NeZero.pos b)).le power 2) (by norm_num)
  exact mean_lower fun i => mean_lower fun j => mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (Clock.low h.warm.low h.warm.high h.warm.time i j))
    (sq_nonneg _)

end Ready
end Recipe

end Clock

end Phase
end Ohmic
