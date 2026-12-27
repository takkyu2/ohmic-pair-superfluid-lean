module

public import Ohmic.Scale

/-! A positive two-component kernel for one bond. The second index inserts an angular difference. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {X J : Type}

theorem gram_sum {A : J → Ker X} {K : Ker X} (h : ∀ j, PSD (A j))
    (he : ∀ x y, HasSum (fun j => A j x y) (K x y)) : PSD K := by
  refine ⟨fun x y => ?_, fun v => ?_⟩
  · exact (he x y).unique (by simpa only [fun j => (h j).symm x y] using he y x)
  have hs : HasSum (fun i => br (A i) v v) (br K v v) := by
    simp only [br_expand]
    exact hasSum_sum fun x _ => hasSum_sum fun y _ =>
      ((he x y).mul_left (v y)).mul_left (v x)
  rw [← hs.tsum_eq]
  exact tsum_nonneg fun i => (h i).nn v

theorem gram_prod (s : Finset J) {A : J → Ker X} (h : ∀ j ∈ s, PSD (A j)) :
    PSD (fun x y => ∏ j ∈ s, A j x y) := by
  induction s using Finset.induction_on with
  | empty =>
    convert (PSD.one (X := X)) using 1
    funext x y; exact prod_empty
  | @insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

def block (a b c : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then c else b) else (if j then b else a)

theorem block_pos {a b c : ℝ} (ha : 0 < a) (hc : b^2 ≤ a*c) : PSD (block a b c) := by
  have hh : 0 ≤ c - b^2/a := sub_nonneg.mpr ((div_le_iff₀ ha).mpr (by rwa [mul_comm]))
  convert ((PSD.rank (fun i : Bool => if i then b else a)).scale (inv_nonneg.mpr ha.le)).add
    ((PSD.rank (fun i : Bool => if i then (1:ℝ) else 0)).scale hh) using 1
  funext i j
  cases i <;> cases j <;> simp [block] <;> field_simp; ring

def slack : ℝ := (1+softness)^2 - 1

theorem slack_pos : 0 < slack := by unfold slack; nlinarith [soft_pos]

theorem slack_tiny : 10000 * slack ≤ 1 := by
  have h : softness ≤ 1/1000000 := div_le_div_of_nonneg_right rare_small (by norm_num)
  unfold slack
  nlinarith [soft_pos]

namespace Slice

variable [AddCommGroup X] [Fintype X]

open scoped ComplexConjugate

def coeff (w : ℤ → ℝ) (j : ℤ) := block (w j) (w (j-1)-w j)
  (w j - 2*w (j-1)+(1+slack)*w (j-2))

theorem coeff_pos {w : ℤ → ℝ} (h : Gentle w) (j : ℤ) : PSD (coeff w j) := by
  refine block_pos (h.1 j) ?_
  have hi := h.2 (j-1)
  rw [sub_add_cancel,sub_sub,show (1:ℤ)+1=2 by decide] at hi
  unfold slack
  linarith

theorem cgram (f : J → ℂ) : PSD (fun x y => (f x * conj (f y)).re) := by
  simpa [Complex.mul_re] using (PSD.rank (fun x => (f x).re)).add
    (PSD.rank (fun x => (f x).im))

def value (χ : Ch X) (a : ℂ) (x : X × Bool) : ℂ :=
  if x.2 then a * conj (χ x.1) else 1

def piece (w : ℤ → ℝ) (χ : Ch X) (a : ℂ) (j : ℤ) (x y : X × Bool) :=
  (coeff w j x.2 y.2 : ℂ)*(χ^j) (x.1-y.1) *
    (value χ a x * conj (value χ a y))

theorem piece_pos {w : ℤ → ℝ} (h : Gentle w) (χ : Ch X) (a : ℂ) (j : ℤ) :
    PSD (fun x y => (piece w χ a j x y).re) := by
  convert ((coeff_pos h j).pull (fun x : X × Bool => x.2)).mul
    (cgram (fun x : X × Bool => (χ^j) x.1 * value χ a x)) using 1
  funext x y
  rw [piece,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul,
    mul_assoc ((coeff w j x.2 y.2 : ℝ) : ℂ)]
  rw [Complex.re_ofReal_mul]
  congr 2
  ring

variable (s : Scale)

theorem shifted (χ : Ch X) (x : X) (i : ℤ) :
    HasSum (fun j : ℤ => (s.w (j-i):ℂ)*(χ^j) x)
      (↑(bond s.w χ x)*(χ^i) x) := by
  have h := (Equiv.hasSum_iff (Equiv.subRight i)).mpr (bond_expansion s.wt s.sym χ x)
  refine (h.mul_right ((χ^i) x)).congr_fun fun j => ?_
  symm
  change (↑(s.w (j-i)):ℂ)*(χ^(j-i)) x * (χ^i) x = _
  rw [mul_assoc,← mul_apply,← zpow_add,sub_add_cancel]

end Slice

end Phase
end Ohmic
