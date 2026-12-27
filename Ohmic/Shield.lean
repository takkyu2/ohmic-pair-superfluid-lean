module

public import Ohmic.Activity

/-! From independent clock integrals to volume-free simultaneous bounds and real likelihood ratios. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E V Ω : Type} [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype Ω]
    [Nonempty Ω] {p : E → Ω → ℂ} {H : E → Finset V}
    {F G : V → (E → Ω) → ℂ} {b δ : ℝ}

def error (F : V → (E → Ω) → ℂ) (i : V) (x : E → Ω) := F i x - 1

omit [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem error_local (hf : ∀ v, Uses (Thin.incident H v) (F v)) (i : V) :
    Uses (Thin.incident H i) (error F i) :=
  fun x y h => congrArg (· - 1) (hf i x y h)

omit [DecidableEq V] [Nonempty Ω] in
theorem error_real (rev : Ω ≃ Ω) (hp : ∀ e x, p e (rev x) = star (p e x))
    (hf : ∀ i y, F i (rev ∘ y) = star (F i y)) :
    LocalSum.RealOn (moment p (error F)) :=
  polarity rev hp fun i y => by rw [error,hf,error,star_sub,star_one]

/-- A local rms test controls simultaneous errors also on cycles. -/
theorem decay (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ v, (Thin.incident H v).card ≤ 6)
    (hp : Normal p) (hb : 1 ≤ b)
    (hd : ∀ e z, ‖p e z‖ ≤ b * (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ v, Uses (Thin.incident H v) (F v))
    (hs : ∀ i, rms (fun x => ‖F i x‖) ≤ δ) (u : Finset V) :
    ‖moment p F u‖ ≤ (b^6 * δ) ^ u.card := by
  have h := light hp (Uses.prod (u:=u) (fun i _ => hf i)) hd
  simp only [norm_prod] at h
  have hr := product_bound hc u (fun i y => ‖F i y‖) (fun _ _ _ => norm_nonneg _)
    (fun i x y he => congrArg norm (hf i x y he))
  rw [mul_pow,← pow_mul,Nat.mul_comm 6]
  refine h.trans (mul_le_mul (pow_le_pow_right₀ hb (spread hz u)) (hr.trans ?_)
    (mean_lower fun _ => prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => rms_nn _) (fun i _ => hs i)

omit [Nonempty Ω] in
theorem sparse_of_decay (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ v, (Thin.incident H v).card ≤ 6)
    (hp : Normal p) (hf : ∀ v, Uses (Thin.incident H v) (F v))
    (hs : ∀ u, ‖moment p F u‖ ≤ LocalSum.budget ^ u.card) :
    LocalSum.Sparse (near H) (moment p F) :=
  ⟨fun v => (near_bound hc v).trans (hz v),by simp [moment,eval_const hp],hs,
    fun _ _ => factor hp hf⟩

theorem sparse_of_rms (hc : ∀ e, (H e).card ≤ 2) (hz : ∀ v, (Thin.incident H v).card ≤ 6)
    (hp : Normal p) (hb : 1 ≤ b)
    (hd : ∀ e z, ‖p e z‖ ≤ b * (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ v, Uses (Thin.incident H v) (F v)) (hδ : 0 ≤ δ)
    (hs : ∀ i, rms (fun x => ‖F i x - 1‖) ≤ δ) (hsmall : b^6 * δ ≤ LocalSum.budget) :
    LocalSum.Sparse (near H) (moment p (error F)) := by
  refine sparse_of_decay hc hz hp (error_local hf) fun u => ?_
  exact (decay hc hz hp hb hd (error_local hf) hs u).trans
    (pow_le_pow_left₀ (by positivity) hsmall _)

omit [Nonempty Ω] in
theorem positive {N : V → Finset V} (h : LocalSum.Sparse N (moment p (error F)))
    (hr : LocalSum.RealOn (moment p (error F))) (u : Finset V) :
    0 < (moment p F u).re := by
  rw [moment,← expand]
  exact LocalSum.positive h hr u

omit [Nonempty Ω] in
theorem ratio {N : V → Finset V} {v : V}
    (h : LocalSum.Sparse N (moment p (error F))) (hr : LocalSum.RealOn (moment p (error F)))
    (k : LocalSum.Sparse N (moment p (error G))) (kr : LocalSum.RealOn (moment p (error G)))
    (he : ∀ i, i ≠ v → F i = G i) (u : Finset V) :
    (moment p F u).re ≤ 2 * (moment p G u).re := by
  rw [moment,← expand,moment,← expand]
  apply LocalSum.ratio h hr k kr (x:=v) _ u
  intro s hs
  exact congrArg (eval p) (funext fun y => prod_congr rfl fun i hi => by
    rw [error,error,he i (fun e => hs (e ▸ hi))])

end Tensor

end Phase
end Ohmic
