module

public import Ohmic.Funds

/-! Only one-point marginals of auxiliary bin sets are needed for the overlap estimate. -/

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

variable {E Ω I : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
    [Fintype I] {p g : Ω → ℝ} {s : Finset E} {σ : Ω → Finset I}
    {η r : ℝ}

def clear (s : Finset E) (σ : Ω → Finset I) (x : E → Ω) :=
  (s : Set E).Pairwise fun i j => Disjoint (σ (x i)) (σ (x j))

def gate (s : Finset E) (g : Ω → ℝ) (σ : Ω → Finset I) (η : ℝ) (x : E → Ω) :=
  η * center s g x * bit (clear s σ x)

omit [Fintype I] [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem gate_uses (s : Finset E) (g : Ω → ℝ) (σ : Ω → Finset I) (η : ℝ) :
    Uses s (gate s g σ η) := by
  intro x y h
  have he : clear s σ x ↔ clear s σ y :=
    ⟨fun hx i hi j hj hn => by dsimp only; rw [← h i hi,← h j hj]; exact hx hi hj hn,
     fun hy i hi j hj hn => by dsimp only; rw [h i hi,h j hj]; exact hy hi hj hn⟩
  simp only [gate,he,center_uses s g x y h]

omit [Fintype I] [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω] in
theorem gate_sandwich (hn : ∀ z, 0 ≤ g z) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (s : Finset E) (σ : Ω → Finset I) (x : E → Ω) :
    0 ≤ gate s g σ η x ∧ gate s g σ η x ≤ center s g x := by
  have h := center_nn s hn x
  exact ⟨mul_nonneg (mul_nonneg hη h) (bit_nn _),(mul_le_of_le_one_right
    (mul_nonneg hη h) (bit_le _)).trans (mul_le_of_le_one_left h hη')⟩

def hit (σ : Ω → Finset I) (b : I) (i j : E) (x : E → Ω) :=
  bit (b ∈ σ (x i)) * bit (b ∈ σ (x j))

omit [Fintype E] [Fintype Ω] [Nonempty Ω] in
theorem collide (s : Finset E) (σ : Ω → Finset I) (x : E → Ω) :
    bit (¬ clear s σ x) ≤ ∑ b, ∑ i ∈ s, ∑ j ∈ s.erase i, hit σ b i j x := by
  have hn (b : I) (i j : E) : 0 ≤ hit σ b i j x := mul_nonneg (bit_nn _) (bit_nn _)
  by_cases h : clear s σ x
  · rw [bit_false (not_not.mpr h)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn ..
  rw [bit_true h]
  unfold clear Set.Pairwise at h
  push Not at h
  obtain ⟨i,hi,j,hj,hne,h⟩ := h
  obtain ⟨b,h₁,h₂⟩ := not_disjoint_iff.mp h
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hn ..) (mem_univ b))
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => hn ..)
    (show i ∈ s from hi))
  refine le_trans ?_ (single_le_sum (fun _ _ => hn ..) (mem_erase.mpr ⟨Ne.symm hne,hj⟩))
  simp [hit,bit_true h₁,bit_true h₂]

def spreadOut (p g : Ω → ℝ) (σ : Ω → Finset I) (r : ℝ) :=
  ∀ b, ∑ z, p z * (g z ^ 2 * bit (b ∈ σ z)) ≤ normalizer p g * r

omit [Fintype I] in
theorem hit_funds (hp : ∀ z, 0 ≤ p z) (h : spreadOut p g σ r)
    {i j : E} (hi : i ∈ s) (hj : j ∈ s.erase i) (b : I) :
    funds p s (fun x => center s g x ^ 2 * hit σ b i j x) ≤ normalizer p g ^ s.card * r^2 := by
  let t : Finset E := {i,j}
  have hne : i ≠ j := (mem_erase.mp hj).1.symm
  have ht : t ⊆ s := insert_subset hi (singleton_subset_iff.mpr (mem_erase.mp hj).2)
  let k (e : E) (z : Ω) := g z ^ 2 * if e ∈ t then bit (b ∈ σ z) else 1
  have he (x : E → Ω) : center s g x ^ 2 * hit σ b i j x = ∏ e ∈ s, k e (x e) := by
    simp only [k,prod_mul_distrib,← prod_filter,show s.filter (· ∈ t) = t by
      ext e; exact mem_filter.trans (and_iff_right_of_imp fun he => ht he)]
    rw [center,prod_pow]
    simp [t,hne,hit]
  simp only [he]
  rw [funds_product]
  refine le_trans (prod_le_prod₀ (g:=fun e => normalizer p g * if e ∈ t then r else 1)
    (fun e _ => sum_nonneg fun z _ => mul_nonneg (hp z) (mul_nonneg (sq_nonneg _) ?_)) ?_) ?_
  · split <;> first | exact bit_nn _ | exact zero_le_one
  · intro e _
    by_cases he' : e ∈ t
    · simpa [k,he'] using h b
    simp [k,he',normalizer]
  rw [prod_mul_distrib,prod_const,← prod_filter,show s.filter (· ∈ t) = t by
    ext e; exact mem_filter.trans (and_iff_right_of_imp fun he => ht he),prod_const]
  simp [t,hne]

theorem overlap_bound (hp : ∀ z, 0 ≤ p z) (hg : 1 ≤ normalizer p g)
    (h : spreadOut p g σ r) (hz : s.card ≤ 6) :
    funds p s (fun x => center s g x ^ 2 * bit (¬clear s σ x)) ≤
      (Fintype.card I : ℝ)*36*r^2 * normalizer p g ^ s.card := by
  let u := normalizer p g ^ s.card * r^2
  have h₀ : 0 ≤ normalizer p g := by linarith
  have h₁ : 0 ≤ u := by unfold u; positivity
  have h₂ (b : I) (i : E) (hi : i ∈ s) :
      ∑ j ∈ s.erase i, funds p s (fun x => center s g x ^ 2 * hit σ b i j x) ≤ 6*u := by
    refine le_trans (sum_le_sum fun j hj => hit_funds hp h hi hj b) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le (s:=s) (a:=i)).trans hz) h₁
  have h₃ (b : I) : ∑ i ∈ s, ∑ j ∈ s.erase i, funds p s
      (fun x => center s g x ^ 2 * hit σ b i j x) ≤ 6*(6*u) := by
    refine (sum_le_sum fun i hi => h₂ b i hi).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity)
  refine (funds_mono hp fun x => mul_le_mul_of_nonneg_left (collide s σ x) (sq_nonneg _)).trans ?_
  simp only [mul_sum,funds_sum]
  refine (sum_le_sum fun b _ => h₃ b).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold u
  exact le_of_eq (by ring)

theorem gate_bound (hp : ∀ z, 0 ≤ p z) (hg : 1 ≤ normalizer p g)
    (h : spreadOut p g σ r) (hz : s.card ≤ 6) (η : ℝ) :
    η^2 * (1-(Fintype.card I : ℝ)*36*r^2) * normalizer p g ^ s.card ≤
      funds p s (fun x => gate s g σ η x ^ 2) := by
  have he (x : E → Ω) :
      gate s g σ η x ^ 2 = η^2 * (center s g x ^ 2 - center s g x ^ 2 * bit (¬clear s σ x)) := by
    by_cases hx : clear s σ x <;> simp [gate,bit,hx,mul_pow]
  simp only [he]
  rw [funds_mul,funds_sub,funds_sq,mul_assoc,sub_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (overlap_bound hp hg h hz) _) (sq_nonneg _)

end Clock

end Phase
end Ohmic
