module

public import Ohmic.Compare

/-! Finite products of absolutely convergent character series and their projected masses. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


theorem complex_product {I : Type} [Fintype I] {D : I → Type}
    {f : (i : I) → D i → ℂ} {v : I → ℂ} (h : ∀ i, HasSum (f i) (v i)) :
    HasSum (fun x : (i : I) → D i => ∏ i, f i (x i)) (∏ i, v i) := by
  revert D f v
  refine Fintype.induction_empty_option (P := fun I _ =>
    ∀ {D : I → Type} {f : (i : I) → D i → ℂ} {v : I → ℂ},
      (∀ i, HasSum (f i) (v i)) →
      HasSum (fun x : (i : I) → D i => ∏ i, f i (x i)) (∏ i, v i)) ?_ ?_ ?_ I
  · intro A B _ e ih D f v h
    let _ := Fintype.ofEquiv B e.symm
    have h₁ := ih (D := fun a => D (e a)) (f := fun a => f (e a))
      (v := fun a => v (e a)) (fun a => h _)
    rw [← e.prod_comp v]
    apply (Equiv.piCongrLeft D e).hasSum_iff.mp
    refine h₁.congr_fun fun x => ?_
    change ∏ i, f i ((Equiv.piCongrLeft D e x) i) = _
    rw [← e.prod_comp (fun i => f i ((Equiv.piCongrLeft D e x) i))]
    simp
  · intro D f v h
    simp
  · intro A _ ih D f v h
    have h₁ := ih (D := fun a => D (some a)) (f := fun a => f (some a))
      (v := fun a => v (some a)) (fun a => h _)
    have hs := (h none).mul h₁ (by
      apply Summable.of_norm
      simp only [norm_mul]
      exact (h none).summable.norm.mul_of_nonneg h₁.summable.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    rw [Fintype.prod_option]
    apply Equiv.piOptionEquivProd.symm.hasSum_iff.mp
    refine hs.congr_fun ?_
    rintro ⟨y,x⟩
    simp [Fintype.prod_option]

variable {I X A : Type} [Fintype I] [AddCommGroup X]

theorem product_expansion {D : I → Type} {w : (i : I) → D i → ℝ}
    {χ : (i : I) → D i → Ch X} {p : I → X → ℝ} (h : ∀ i, Expansion (p i) (w i) (χ i)) :
    Expansion (fun x => ∏ i, p i x) (fun y : (i : I) → D i => ∏ i, w i (y i))
      (fun y => ∏ i, χ i (y i)) := by
  intro x
  rw [Complex.ofReal_prod]
  exact (complex_product (fun i => h i x)).congr_fun fun y => by
    simp only [Complex.ofReal_prod,_root_.prod_apply,prod_mul_distrib]

theorem harmonic_mul (k : ℕ) (u v : I → ℤ) :
    harmonic k u * harmonic k v = harmonic k (u+v) := by
  ext θ
  simp only [mul_apply,harmonic_apply,Pi.add_apply,add_smul,sum_add_distrib,AddChar.map_add_eq_mul]

theorem harmonic_inv (k : ℕ) (u : I → ℤ) :
    (harmonic k u)⁻¹ = harmonic k (-u) := by
  apply AddChar.ext
  intro θ
  simp only [AddChar.inv_apply,harmonic_apply,Pi.neg_apply,smul_neg,neg_smul]

variable {w : A → ℝ} {D : A → I → ℤ} {p : (k : ℕ) → (I → Mesh k) → ℝ}

def atCharge (w : A → ℝ) (D : A → I → ℤ) (u : I → ℤ) :=
  ∑' a, w a * bit (D a + u = 0)

theorem mesh_fix [DecidableEq I] (h : Weight w)
    (hp : ∀ k, Expansion (p k) w (fun a => harmonic k (D a))) (u : I → ℤ) :
    Tendsto (fun k => avg (fun θ => (p k θ:ℂ) * harmonic k u θ))
      atTop (𝓝 (atCharge w D u : ℂ)) := by
  have hv : ∀ a, ‖(w a:ℂ)‖ ≤ w a := fun a => by
    rw [Complex.norm_real,Real.norm_of_nonneg (h.nn _)]
  have hh := enforce h _ (fun a => D a+u) hv
  simp only [← harmonic_mul,mul_apply,← mul_assoc,tsum_mul_right,
    fun k θ => (hp k θ).tsum_eq] at hh
  simpa only [atCharge,Complex.ofReal_tsum,Complex.ofReal_mul] using hh

omit [AddCommGroup X] in
theorem avg_re [Fintype X] (f : X → ℂ) :
    (avg f).re = mean (fun x => (f x).re) := by
  have he : (Fintype.card X : ℂ)⁻¹ = (↑((Fintype.card X:ℝ)⁻¹) : ℂ) := by simp
  simp only [avg,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mean,Complex.re_sum]

theorem mesh_pair [DecidableEq I] (h : Weight w)
    (hp : ∀ k, Expansion (p k) w (fun a => harmonic k (D a))) (u : I → ℤ) :
    Tendsto (fun k => mean (fun θ => p k θ * cs (harmonic k u) θ))
      atTop (𝓝 ((atCharge w D u + atCharge w D (-u))/2)) := by
  have hh := mesh_fix h hp u
  have hg := mesh_fix h hp (-u)
  have he := (Complex.continuous_re.tendsto _).comp ((hh.add hg).div_const 2)
  simp only [Function.comp_def,Complex.div_ofNat_re,Complex.add_re,avg_re,← harmonic_inv,
    AddChar.inv_apply,AddChar.map_neg_eq_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.conj_re,← two_mul,mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] at he
  simpa only [cs,mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] using he

end Phase
end Ohmic
