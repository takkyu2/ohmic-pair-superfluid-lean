module

public import Ohmic.Ginibre

/-! Positive Fourier expansions and the cosine interaction. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

open Fock Finset

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

variable {A B : Type} {w : A → ℝ} {q : B → ℝ} [Fintype X]

def Expansion (p : X → ℝ) (w : A → ℝ) (χ : A → Ch X) : Prop :=
  ∀ x, HasSum (fun a => (w a:ℂ)*χ a x) (p x:ℂ)

theorem term_norm (h : Weight w) (χ : A → Ch X) (x : X) (a : A) :
    ‖(w a:ℂ)*χ a x‖ = w a := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.nn _),AddChar.norm_apply,mul_one]

theorem char_total (h : Weight w) (χ : A → Ch X) (x : X) :
    Summable (fun a => (w a:ℂ)*χ a x) :=
  .of_norm_bounded h.sum (fun a => (term_norm h χ x a).le)

variable {f g : X → ℝ} {χ : A → Ch X} {ψ : B → Ch X}

omit [Fintype X] in
theorem Expansion.re (he : Expansion f w χ) (x : X) :
    HasSum (fun a => w a * cs (χ a) x) (f x) := by
  simpa [cs,Function.comp_def] using (he x).map Complex.reCLM.toAddMonoidHom
    Complex.continuous_re

theorem Expansion.safe (he : Expansion f w χ) (h : Weight w) : Safe f :=
  Safe.limit (r := fun l : Finset A => fun x => ∑ i ∈ l, w i * cs (χ i) x)
    (.of_forall fun l => Safe.fsum l fun i _ => (safe_cos _).scale (h.nn i)) he.re

theorem Expansion.mul (he : Expansion f w χ) (hd : Expansion g q ψ)
    (h : Weight w) (k : Weight q) : Expansion (fun x => f x*g x)
    (fun z : A × B => w z.1*q z.2) (fun z => χ z.1 * ψ z.2) := by
  intro x
  rw [Complex.ofReal_mul]
  have H := h.pair k
  have ht : Summable (fun z : A × B => ((w z.1:ℂ)*χ z.1 x)*((q z.2:ℂ)*ψ z.2 x)) :=
    .of_norm_bounded H.sum fun z => by
      rw [norm_mul,term_norm h χ,term_norm k ψ]
  refine ((he x).mul (hd x) ht).congr_fun fun z => ?_
  simp only [Complex.ofReal_mul,mul_apply]
  ring

omit [Fintype X] in
theorem Expansion.push (he : Expansion f w χ) {u : A → B}
    (h : Push w u q) (heq : ∀ i, χ i = ψ (u i)) : Expansion f q ψ := by
  intro x
  refine ((he x).tsum_fiberwise u).congr_fun fun j => ?_
  rw [_root_.tsum_subtype (f := fun i : A => (w i:ℂ)*χ i x),← (h j).tsum_eq,Complex.ofReal_tsum,← tsum_mul_right]
  refine tsum_congr fun i => ?_
  by_cases hi : u i = j <;> simp [Set.indicator,bit,hi,heq]

theorem Safe.prod {ι : Type} (l : Finset ι) {p : ι → X → ℝ}
    (hp : ∀ i ∈ l, Safe (p i)) : Safe (fun x => ∏ i ∈ l, p i x) := by
  induction l using Finset.induction_on with
  | empty =>
    convert (safe_one (X := X)) using 1
    funext x; exact Finset.prod_empty
  | @insert i l hi ih =>
    simp only [prod_insert hi]
    exact (hp i (mem_insert_self ..)).mul (ih fun j hj => hp j (mem_insert_of_mem hj))

namespace Bessel

variable {t : ℝ}

omit [Fintype X] in
theorem char_sum (t : ℝ) (χ : Ch X) (x : X) :
    HasSum (fun k : ℤ => (d t k:ℂ)*(χ^k) x) (Complex.exp (t*χ x)) := by
  rw [Complex.exp_eq_exp_ℂ]
  have hi : Function.Injective (fun k : ℕ => (k:ℤ)) := Int.ofNat_injective
  apply (hi.hasSum_iff (fun k hk => ?_)).mp
  · refine (NormedSpace.expSeries_div_hasSum_exp ((t:ℂ)*χ x)).congr_fun fun k => ?_
    simp [d,poisson,AddChar.zpow_apply,mul_pow]
    ring
  have h : k < 0 := by
    by_contra! h
    exact hk ⟨k.toNat,by simp [h]⟩
  simp [d,onInt,not_le.mpr h]

theorem expansion (ht : 0 < t) (χ : Ch X) :
    Expansion (fun x => Real.exp (2*t*cs χ x)) (I t) (fun j => χ^j) := by
  have h : Weight (d t) := ⟨(law ht).nn,(law ht).summable⟩
  apply Expansion.push (χ := fun z : ℤ × ℤ => χ^z.1 * (χ⁻¹)^z.2) _ (push ht)
    (fun i => by rw [zpow_sub,inv_zpow])
  intro x
  rw [Complex.ofReal_exp,show (↑(2*t*cs χ x):ℂ) = t*χ x + t*χ⁻¹ x by
    rw [AddChar.inv_apply,AddChar.map_neg_eq_conj,← mul_add,Complex.add_conj]
    push_cast; unfold cs; ring,Complex.exp_add]
  have hu := char_total (h.pair h) (fun z => χ^z.1 * (χ⁻¹)^z.2) x
  have hv : Summable (fun z : ℤ × ℤ =>
      ((d t z.1:ℂ)*(χ^z.1) x)*((d t z.2:ℂ)*((χ⁻¹)^z.2) x)) := by
    refine hu.congr fun z => ?_
    simp only [Complex.ofReal_mul,mul_apply]; ring
  refine ((char_sum t χ x).mul (char_sum t χ⁻¹ x) hv).congr_fun fun z => ?_
  simp only [Complex.ofReal_mul,mul_apply]; ring

end Bessel

end Phase
end Ohmic
