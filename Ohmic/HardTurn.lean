module

public import Ohmic.HardBond

/-! A positive local isometry when one endpoint has fixed occupation. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

structure Angle where
  c : ℝ
  v : ℝ
  hc : 0 ≤ c
  hv : 0 ≤ v
  unit : c^2 + v^2 = 1

variable {i j k l : V} {f g : Basis V n → ℝ}

namespace Angle

variable (a : Angle)

theorem c_le : a.c ≤ 1 := by nlinarith [a.unit,sq_nonneg a.v]

def turn (i j : V) (f : Basis V n → ℝ) (x : Basis V n) :=
  if x.val true i = x.val true j then f x else a.c*f x + a.v*f (both x i j)

theorem turn_pure (hf : Pure f) (i j : V) : Pure (a.turn i j f) := by
  constructor
  · intro x
    unfold turn
    split
    · exact hf.1 _
    exact add_nonneg (mul_nonneg a.hc (hf.1 _)) (mul_nonneg a.hv (hf.1 _))
  intro x ht
  by_cases hx : f x = 0
  · have hy : f (both x i j) ≠ 0 := by intro h; simp [turn,hx,h] at ht
    simpa only [both_back] using (hf.2 _ hy).both i j
  exact hf.2 _ hx

theorem turn_fixed (hf : Fixed f k) (hki : k ≠ i) (hkj : k ≠ j) :
    Fixed (a.turn i j f) k := by
  have he (x) (h : a.turn i j f x ≠ 0) :
      ∃ y, f y ≠ 0 ∧ x.val true k = y.val true k := by
    by_cases hx : f x = 0
    · have hy : f (both x i j) ≠ 0 := by intro h'; simp [turn,hx,h'] at h
      exact ⟨_,hy,by rw [both_val,Equiv.swap_apply_of_ne_of_ne hki hkj]⟩
    exact ⟨x,hx,rfl⟩
  intro x y hx hy
  obtain ⟨u,hu,he₁⟩ := he x hx
  obtain ⟨w,hw,he₂⟩ := he y hy
  rw [he₁,he₂,hf u w hu hw]

theorem turn_product (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → x.val true i = y.val true i)
    (j : V) (x : Basis V n) :
    a.turn i j f x * a.turn i j g x =
      (1 - a.v^2*different x i j)*(f x*g x) +
      a.v^2*different x i j*(f (both x i j)*g (both x i j)) := by
  by_cases hx : x.val true i = x.val true j
  · simp [turn,different,hx]
  have h₁ : f x * g (both x i j) = 0 := by
    by_cases hg : g (both x i j) = 0
    · simp [hg]
    by_cases hf : f x = 0
    · simp [hf]
    exact (hx (by simpa only [both_val,Equiv.swap_apply_left] using h _ _ hf hg)).elim
  have h₂ : f (both x i j) * g x = 0 := by
    by_cases hg : g x = 0
    · simp [hg]
    by_cases hf : f (both x i j) = 0
    · simp [hf]
    exact (hx (by simpa only [both_val,Equiv.swap_apply_left] using (h _ _ hf hg).symm)).elim
  simp only [turn,different,ite_eq_right hx]
  linear_combination f x*g x*a.unit + a.c*a.v*h₁ + a.c*a.v*h₂

theorem weighted (h : ∀ x y, f x ≠ 0 → g y ≠ 0 → x.val true i = y.val true i)
    (j : V) (w : Basis V n → ℝ) :
    (∑ x, w x * (a.turn i j f x * a.turn i j g x)) =
      ∑ x, (w x + a.v^2*different x i j*(w (both x i j)-w x))*(f x*g x) := by
  simp only [a.turn_product h j]
  simp only [mul_add (w _),Finset.sum_add_distrib]
  rw [← reindex (fun x => w x * (a.v^2*different x i j*(f (both x i j)*g (both x i j)))) i j,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [both_back,diff_both]
  ring

theorem norm (hi : Fixed f i) (j : V) : scalarNorm (a.turn i j f) = scalarNorm f := by
  simpa only [scalarNorm,sq,one_mul,sub_self,mul_zero,add_zero] using
    a.weighted (f:=f) (g:=f) hi j (fun _ => 1)

end Angle

end Ohmic.Fock.Hard
