module

public import Ohmic.Kernel

/-! Series reduction by eliminating internal angles before the mesh limit. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

open Fock Finset

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def mean {A : Type} [Fintype A] (g : A → ℝ) :=
  (Fintype.card A:ℝ)⁻¹ * ∑ i, g i

theorem mean_lower {A : Type} [Fintype A] [Nonempty A] {g : A → ℝ} {b : ℝ}
    (h : ∀ i, b ≤ g i) : b ≤ mean g := by
  have hp : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean,le_inv_mul_iff₀ hp]
  simpa using (sum_le_sum (s := Finset.univ) fun i _ => h i)

omit [AddCommGroup X] in
theorem mean_cast [Fintype X] (g : X → ℝ) :
    (mean g:ℂ) = avg (fun i => (g i:ℂ)) := by simp [mean,avg]

structure Ferro (w : ℤ → ℝ) (b : ℝ) : Prop where
  wt : Weight w
  sym : Mirror w
  pos : 0 < b
  lower : ∀ {X : Type} [AddCommGroup X] [Fintype X] (χ : Ch X) (x : X), b ≤ bond w χ x
  twice : ∀ {X : Type} [AddCommGroup X] [Fintype X] (χ : Ch X), Twin (bond w χ)

namespace Ferro

variable {w u : ℤ → ℝ} {b c : ℝ}

theorem cosine {t : ℝ} (ht : 0 < t) : Ferro (Bessel.I t) (Real.exp (-(2*t))) := by
  refine ⟨Bessel.weight ht,Bessel.even t,Real.exp_pos _,?_,?_⟩
  · intro X _ _ χ x
    rw [bond_cos ht,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (cs_abs χ x)).1 ht.le]
  · intro X _ _ χ
    have he : bond (Bessel.I t) χ = fun x => Real.exp (2*t*cs χ x) := funext (bond_cos ht χ)
    rw [he]
    exact twin_cos χ (by positivity)

theorem divide (h : Ferro w b) {d : ℝ} (hd : 0 < d) :
    Ferro (fun j => w j/d) (b/d) := by
  refine ⟨⟨fun j => div_nonneg (h.wt.nn _) hd.le,h.wt.sum.div_const _⟩,fun j => by
    rw [h.sym j],div_pos h.pos hd,?_,?_⟩
  · intro X _ _ χ x
    rw [bond_scale]
    exact div_le_div_of_nonneg_right (h.lower χ x) hd.le
  · intro X _ _ χ
    convert (h.twice χ).scale d⁻¹ using 1
    funext x
    rw [bond_scale,div_eq_inv_mul]

theorem joint (h : Ferro w b) (k : Ferro u c) : Weight (fun j => w j*u j) := by
  have ht : 0 ≤ ∑' i, u i := tsum_nonneg k.wt.nn
  exact ⟨fun j => mul_nonneg (h.wt.nn _) (k.wt.nn _),
    Summable.of_nonneg_of_le (fun j => mul_nonneg (h.wt.nn j) (k.wt.nn j))
      (fun j => mul_le_mul_of_nonneg_left (k.wt.sum.le_tsum j (fun i _ => k.wt.nn i))
        (h.wt.nn _)) (h.wt.sum.mul_right _)⟩

def left (χ : Ch X) (k : ℕ) : Ch (X × (Unit → Mesh k)) :=
  χ.compAddMonoidHom (AddMonoidHom.fst _ _) *
  (harmonic k (fun _ : Unit => 1)).compAddMonoidHom (AddMonoidHom.snd _ _)

def right (X : Type) [AddCommGroup X] (k : ℕ) : Ch (X × (Unit → Mesh k)) :=
  ((harmonic k (fun _ : Unit => 1))⁻¹).compAddMonoidHom (AddMonoidHom.snd _ _)

def joinK (w u : ℤ → ℝ) (χ : Ch X) (k : ℕ) (p : X × (Unit → Mesh k)) :=
  bond w (left χ k) p * bond u (right X k) p

theorem product_phase (χ : Ch X) (k : ℕ) (x : X) (θ : Unit → Mesh k) (i j : ℤ) :
    (left χ k ^ i * right X k ^ j) (x,θ) =
    (χ^i) x * harmonic k (fun _ : Unit => i-j) θ := by
  simp only [left,right,mul_apply,AddChar.zpow_apply,AddChar.compAddMonoidHom_apply,
    AddChar.inv_apply,harmonic_apply,
    Fintype.sum_unique,one_smul,AddChar.map_neg_eq_inv,mul_zpow,
    AddChar.map_zsmul_eq_zpow,inv_zpow,mul_assoc]
  rw [zpow_sub₀ (show root k (θ default) ≠ 0 from fun e => by
    have hh := (root k).norm_apply (θ default); rw [e,norm_zero] at hh; norm_num at hh),
    div_eq_mul_inv]
  rfl

variable [Fintype X]

theorem phase_limit (h : Ferro w b) (k : Ferro u c) (χ : Ch X) (x : X) :
    Tendsto (fun l => mean (fun θ => joinK w u χ l (x,θ))) atTop
      (𝓝 (bond (fun j => w j*u j) χ x)) := by
  let W := fun p : ℤ × ℤ => w p.1*u p.2
  let v := fun p : ℤ × ℤ => (W p:ℂ)*(χ^p.1) x
  let q := fun p : ℤ × ℤ => fun _ : Unit => p.1-p.2
  have hw : Weight W := h.wt.pair k.wt
  have h0 := enforce hw v q (fun a => (term_norm hw (fun z => χ^z.1) x a).le)
  have hv (l : ℕ) (θ : Unit → Mesh l) :
      ∑' a, v a * harmonic l (q a) θ = (joinK w u χ l (x,θ) : ℂ) := by
    have he := (bond_expansion h.wt h.sym (left χ l)).mul
      (bond_expansion k.wt k.sym (right X l)) h.wt k.wt
    apply HasSum.tsum_eq
    apply (he (x,θ)).congr_fun
    intro a
    simp only [v,W,q,product_phase,mul_assoc]
  have he : (∑' a, v a * bit (q a = 0)) = (bond (fun j => w j*u j) χ x:ℂ) := by
    let f := fun a => v a * (bit (q a = 0):ℂ)
    have hi : Function.Injective (fun j : ℤ => (j,j)) := fun _ _ e => congrArg Prod.fst e
    apply HasSum.tsum_eq
    apply (hi.hasSum_iff (f:=f) (fun ⟨i,j⟩ hn => ?_)).mp
    · refine (bond_expansion (h.joint k) (fun j => by rw [h.sym j,k.sym j]) χ x).congr_fun
        fun j => ?_
      simp [f,v,W,q,bit,funext_iff]
    have hne : q (i,j) ≠ 0 := fun hs => hn ⟨i,Prod.ext rfl
      (sub_eq_zero.mp (congrFun hs ()))⟩
    simp [f,bit_false hne]
  rw [he] at h0
  simp only [hv,← mean_cast] at h0
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h0

omit [Fintype X] in
theorem series (h : Ferro w b) (k : Ferro u c) :
    Ferro (fun j => w j*u j) (b*c) := by
  refine ⟨h.joint k,fun j => by rw [h.sym j,k.sym j],mul_pos h.pos k.pos,?_,?_⟩
  · intro X _ _ χ x
    exact ge_of_tendsto (h.phase_limit k χ x) (.of_forall fun l => mean_lower fun θ =>
      mul_le_mul (h.lower _ _) (k.lower _ _) k.pos.le (h.pos.trans_le (h.lower _ _)).le)
  · intro X _ _ χ
    refine Twin.limit (w := fun l x => mean (fun θ => joinK w u χ l (x,θ))) ?_
      (h.phase_limit k χ)
    exact .of_forall fun l => ((h.twice (left χ l) |>.mul (k.twice (right X l))).sum_over
      ((odd_mesh l).pi Unit)).scale _

end Ferro

end Phase
end Ohmic
