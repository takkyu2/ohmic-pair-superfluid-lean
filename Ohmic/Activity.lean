module

public import Ohmic.Independent

/-! Locality and reality of activities at arbitrary real Fourier phases. -/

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
    {R : Type} [CommSemiring R]

/-- Outside the observed coordinates, two normalized laws are interchangeable. -/
theorem marginal {p q : E → Ω → R} (hp : Normal p) (hq : Normal q)
    {s : Finset E} (he : ∀ i ∈ s, p i = q i) {f : (E → Ω) → R} (hf : Uses s f) :
    eval p f = eval q f := by
  have hw (x y : E → Ω) :
      weight p (mix s x y) * weight q (mix s y x) = weight p x * weight q y := by
    simp only [weight,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      by_cases h : i ∈ s
      · simp [mix,h,he i h,mul_comm]
      simp [mix,h]
  have h := (swap s).sum_comp (fun z : (E → Ω) × (E → Ω) =>
    weight p z.1 * weight q z.2 * f z.1)
  simp only [swap,Equiv.coe_fn_mk,Fintype.sum_prod_type,hw,hf.right (Subset.refl s)] at h
  have h₁ (x y : E → Ω) : weight p x * weight q y * f y = weight p x * (weight q y * f y) :=
    mul_assoc ..
  have h₂ (x y : E → Ω) : weight p x * weight q y * f x = weight p x * f x * weight q y := by ring
  simp only [h₁,h₂,← mul_sum,hq.sum,mul_one,← sum_mul,hp.sum,one_mul] at h
  exact h.symm

omit [DecidableEq V] in
theorem polarity {p : E → Ω → ℂ} {F : V → (E → Ω) → ℂ}
    (rev : Ω ≃ Ω) (hp : ∀ e x, p e (rev x) = star (p e x))
    (hf : ∀ i y, F i (rev ∘ y) = star (F i y)) :
    LocalSum.RealOn (moment p F) := by
  intro u
  let r : (E → Ω) ≃ (E → Ω) := Equiv.arrowCongr (Equiv.refl E) rev
  have h := r.sum_comp (fun y => weight p y * ∏ i ∈ u, F i y)
  have h₁ (y : E → Ω) : weight p (r y) = star (weight p y) := by
    simp only [weight,star_prod]
    exact prod_congr rfl fun i _ => hp i (y i)
  have h₂ (i : V) (y : E → Ω) : F i (r y) = star (F i y) := hf i y
  simp only [h₁,h₂,← star_prod,← star_mul',← star_sum] at h
  have him := congrArg Complex.im h
  change (star (moment p F u)).im = (moment p F u).im at him
  change -(moment p F u).im = (moment p F u).im at him
  linarith

variable {H : E → Finset V}

omit [DecidableEq E] in
theorem near_subset (H : E → Finset V) (v : V) :
    near H v ⊆ (Thin.incident H v).biUnion (fun e => (H e).erase v) := by
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨e,he,mem_erase.mpr ⟨hne,hj⟩⟩

omit [DecidableEq E] in
theorem near_bound (hc : ∀ e, (H e).card ≤ 2) (v : V) :
    (near H v).card ≤ (Thin.incident H v).card := by
  refine (card_le_card (near_subset H v)).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := Thin.incident H v) (f:=fun e => ((H e).erase v).card)
    (g:=fun _ => 1) (fun i hi => by
      rw [card_erase_of_mem (mem_filter.mp hi).2]
      have := hc i
      omega)

theorem spread {d : ℕ} (hz : ∀ v, (Thin.incident H v).card ≤ d) (u : Finset V) :
    (u.biUnion (Thin.incident H)).card ≤ u.card*d := by
  exact card_biUnion_le.trans (by simpa using sum_le_sum (s:=u) (g:=fun _ => d) fun i _ => hz i)

variable [Nonempty Ω]

def white (E Ω : Type) [Fintype Ω] (_ : E) (_ : Ω) := (Fintype.card Ω : ℂ)⁻¹

omit [DecidableEq E] [Fintype E] in
theorem white_normal : Normal (white E Ω) := fun e => by simp [white,Fintype.card_ne_zero]

omit [Nonempty Ω] in
theorem white_weight (y : E → Ω) :
    weight (white E Ω) y = (Fintype.card (E → Ω) : ℂ)⁻¹ := by
  simp [weight,white]

theorem light {p : E → Ω → ℂ} (hp : Normal p) {s : Finset E}
    {f : (E → Ω) → ℂ} (hf : Uses s f) {b : ℝ}
    (hd : ∀ e z, ‖p e z‖ ≤ b * (Fintype.card Ω : ℝ)⁻¹) :
    ‖eval p f‖ ≤ b ^ s.card * mean (fun x => ‖f x‖) := by
  let q := fun e => if e ∈ s then p e else white E Ω e
  have hq : Normal q := fun e => by
    by_cases h : e ∈ s
    · simpa only [q,ite_eq_left h] using hp e
    simpa only [q,ite_eq_right h] using (white_normal (E := E) (Ω := Ω)) e
  have hw (y : E → Ω) :
      ‖weight q y‖ ≤ b ^ s.card * (Fintype.card (E → Ω) : ℝ)⁻¹ := by
    rw [weight,norm_prod]
    calc
      _ ≤ ∏ e, ((if e ∈ s then b else 1) * (Fintype.card Ω : ℝ)⁻¹) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro e _
        by_cases he : e ∈ s
        · simpa only [q,ite_eq_left he] using hd e (y e)
        simp [q,he,white]
      _ = _ := by
        rw [prod_mul_distrib,← prod_filter,prod_const,prod_const,filter_mem_eq_inter,univ_inter]
        simp [inv_pow]
  rw [marginal hp hq (s:=s) (fun i hi => (ite_eq_left hi).symm) hf,eval,mean,← mul_assoc,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

end Tensor

end Phase
end Ohmic
