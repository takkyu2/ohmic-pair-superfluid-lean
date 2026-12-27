module

public import Ohmic.Reserve

/-! The complex edge masses stay separated from zero on a fixed disk. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {E X : Type} [Fintype E] [DecidableEq E] [AddCommGroup X] [Fintype X]
    {b n K : ℕ} {J u T ρ w r : ℝ} {p : E → Hidden b n → ℂ} {f : Hidden b n → ℤ} {a : E → ℂ}
    {d : Device (Hidden b n) b n} {t : Time (bins b) n → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem Shift.guard (h : Shift p f J u ρ) (ha : ∀ i, ‖a i‖ ≤ edgeRadius T ρ)
    (hd : Calibrated d (4*u) T w r t K) (he : d.p = liftRaw b u)
    (hl : ∀ i, 1/2 ≤ ‖edgeMass d.g p i‖) :
    Guard d (bias p a f) := by
  refine ⟨by rw [he]; exact h.le ha,fun e => ?_⟩
  have hb : ‖edgeMass d.g (bias p a f) e - edgeMass d.g p e‖ ≤ 1/4 := by
    rw [edgeMass,edgeMass,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have ht : 0 < envelope T := Real.exp_pos _
    refine le_trans (b:=normalizer d.p d.g / (4*envelope T)) ?_
      ((div_le_iff₀ (by positivity)).mpr (by linarith [envelope_bound hd]))
    rw [normalizer,sum_div,he]
    refine sum_le_sum fun z _ => ?_
    rw [← sub_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hd.gn _),
      ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (h.change ha e z) (sq_nonneg _)
  have hh := norm_sub_norm_le (edgeMass d.g p e) (edgeMass d.g (bias p a f) e)
  rw [norm_sub_rev] at hh
  linarith [hl e]

def charges (p : Recipe) (S : Finset (Fin (bins b))) (s : Bool) (z : Hidden b n) :=
  channel s (fun σ => flux σ (p.reveal S z))

omit [Fintype E] [DecidableEq E] in
theorem shift_paint {P : Recipe} (S : Finset (Fin (bins b))) (hr : Reserve J u ρ)
    (hj : 0 ≤ J) (φ : E → Hidden b n → Ch X) (x : X) (s : Bool) :
    Shift (paint (liftRaw b J) φ x) (charges P S s) J u ρ := by
  refine ⟨fun e z => ?_,fun z => ?_,hr,hj⟩
  · rw [paint,norm_mul,Complex.norm_real,Real.norm_of_nonneg (liftRaw_nn hj _),
      AddChar.norm_apply,mul_one]
  exact (channel_bound s (P.reveal S z)).trans_eq (by rw [P.reveal_visits])

omit [Fintype E] [DecidableEq E] in
theorem paint_mass {Ω : Type} [Fintype Ω] {v : Device Ω b n} {φ : E → Ω → Ch X}
    {k : E → X → ℝ} {rev : Ω ≃ Ω} (he : Splits v φ k) (hr : Reflection v rev φ)
    (hn : ∀ z, 0 ≤ v.p z) (hc : ∀ e x, 1 ≤ 2 * (k e x * normalizer v.p v.g))
    (x : X) (e : E) :
    1/2 ≤ ‖edgeMass v.g (paint v.p φ x) e‖ := by
  rw [edgeMass,(he.tilt hr hn (by norm_num) hc x).paid,Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (by linarith [hc e x]) (le_abs_self _)

end Clock.Dyson

end Phase
end Ohmic
