module

public import Ohmic.Positive
public import Ohmic.Series
public import Mathlib.Analysis.Fourier.ZMod

/-! Ginibre's two replicas on a finite angular mesh of odd order. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

open Fock Finset

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

abbrev Ch (X : Type) [AddCommGroup X] := AddChar X ℂ

def OddOrder (X : Type) [AddCommGroup X] := ∀ x : X, x+x=0 → x=0

theorem OddOrder.prod (hx : OddOrder X) (hy : OddOrder Y) : OddOrder (X × Y) :=
  fun _ h => Prod.ext (hx _ (congrArg Prod.fst h)) (hy _ (congrArg Prod.snd h))

theorem OddOrder.pi (hx : OddOrder X) (A : Type) : OddOrder (A → X) :=
  fun f h => funext fun i => hx (f i) (congrFun h i)

theorem odd_mesh (k : ℕ) : OddOrder (ZMod (2*k+1)) := by
  intro x h
  have he : (↑(2*k+1:ℕ) : ZMod (2*k+1))*x = 0 := by rw [ZMod.natCast_self,zero_mul]
  rw [Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat,add_mul,one_mul,mul_comm (2:ZMod (2*k+1)),mul_assoc,
    two_mul x,h,mul_zero,zero_add] at he
  exact he

theorem duplicate [Fintype X] (h : OddOrder X) {A : Type} [AddCommMonoid A] (f : X → X → A) :
    ∑ x, ∑ y, f (x+y) (x-y) = ∑ x, ∑ y, f x y := by
  let r : X × X → X × X := fun p => (p.1+p.2,p.1-p.2)
  have hi : Function.Injective r := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    rw [show r (x,y) = (x+y,x-y) from rfl,show r (z,w) = (z+w,z-w) from rfl,Prod.mk.injEq] at he
    have hx : x = z := sub_eq_zero.mp (h _ (by
      rw [show (x-z)+(x-z)=((x+y)-(z+w))+((x-y)-(z-w)) by abel,he.1,he.2]; simp))
    subst z
    exact Prod.ext rfl (add_left_cancel he.1)
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi)
  have hh := Equiv.sum_comp e (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  exact hh

def Twin (p : X → ℝ) := PSD (fun x y => p (x+y) * p (x-y))

namespace Twin
variable {p q : X → ℝ}

theorem one : Twin (fun _ : X => 1) := by simpa [Twin] using PSD.one (X := X)

theorem mul (hp : Twin p) (hq : Twin q) : Twin (fun x => p x * q x) := by
  unfold Twin
  convert PSD.mul hp hq using 1
  funext x y; ring

theorem prod {ι : Type} (l : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ l, Twin (f i)) :
    Twin (fun x => ∏ i ∈ l, f i x) := by
  induction l using Finset.induction_on with
  | empty =>
    convert (one (X := X)) using 1
    funext x
    exact Finset.prod_empty
  | @insert i l hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem scale (hp : Twin p) (a : ℝ) : Twin (fun x => a*p x) := by
  unfold Twin
  convert PSD.scale hp (sq_nonneg a) using 1
  funext x y; ring

theorem pull (hp : Twin p) (f : Y →+ X) : Twin (fun y => p (f y)) := by
  simpa only [Twin,map_add,map_sub] using PSD.pull hp f

theorem limit {ι : Type} {l : Filter ι} [l.NeBot] {w : ι → X → ℝ}
    (hw : ∀ᶠ i in l, Twin (w i)) (he : ∀ x, Tendsto (fun i => w i x) l (𝓝 (p x))) : Twin p := by
  let A := fun i x y => w i (x+y)*w i (x-y)
  have hh (x y : X) : Tendsto (fun i => A i x y) l (𝓝 (p (x+y)*p (x-y))) := (he _).mul (he _)
  refine ⟨fun x y => tendsto_nhds_unique_of_eventuallyEq (hh x y) (hh y x) ?_,fun v => ?_⟩
  · exact hw.mono fun i h => PSD.symm h x y
  exact ge_of_tendsto (br_tendsto hh v v) (hw.mono fun i h => PSD.nn h v)

theorem sum_over [Fintype Y] (hy : OddOrder Y) {g : X × Y → ℝ} (hg : Twin g) :
    Twin (fun x => ∑ i, g (x,i)) := by
  let K : Ker (X × Y) := fun x y => g (x+y)*g (x-y)
  let F : X → Vec (X × Y) := fun x => ∑ i, ket (x,i)
  have he : (fun x y : X => (∑ i, g (x+y,i))*(∑ i, g (x-y,i))) =
      (fun x y => br K (F x) (F y)) := by
    funext x y
    rw [sum_mul]
    unfold F
    rw [br_sum]
    simp only [mul_sum,br_sum',br_kk,K,Prod.mk_add_mk,Prod.mk_sub_mk]
    exact (duplicate hy (fun i j => g (x+y,i)*g (x-y,j))).symm
  rw [Twin,he]
  exact ⟨fun _ _ => PSD.swap hg _ _,fun v => by
    have hh := PSD.nn hg (∑ x ∈ v.support, v x • F x)
    rw [br_expand]
    rw [br_sum] at hh
    simpa only [br_smul,br_sum',br_smul',mul_sum,mul_left_comm,K] using hh⟩

end Twin

variable [Fintype X]

def cs (χ : Ch X) (x : X) := (χ x).re

theorem cs_pair (χ : Ch X) (x y : X) :
    cs χ (x+y) + cs χ (x-y) = 2 * cs χ x * cs χ y := by
  simp only [sub_eq_add_neg,cs,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem cs_gap (χ : Ch X) (x y : X) :
    cs χ (x+y) - cs χ (x-y) = -2 * (χ x).im * (χ y).im := by
  simp only [sub_eq_add_neg,cs,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem twin_cos (χ : Ch X) {a : ℝ} (ha : 0 ≤ a) :
    Twin (fun x => Real.exp (a*cs χ x)) := by
  unfold Twin
  simp only [← Real.exp_add,← mul_add,cs_pair,← mul_assoc]
  simpa only [← mul_assoc] using ((PSD.rank (cs χ)).scale (mul_nonneg ha zero_le_two)).exp

end Phase
end Ohmic
