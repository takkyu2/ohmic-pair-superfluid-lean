module

public import Ohmic.Bessel

/-! A chain of three cosine bonds and an annealed deletion at the middle. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

namespace Bessel

variable {t : ℝ}

variable {r a : ℝ}

def B (t : ℝ) (j : ℤ) := I t j / I t 0

theorem B_pos (ht : 0 < t) (j : ℤ) : 0 < B t j := div_pos (pos ht _) (pos ht _)

theorem B_le (ht : 0 < t) (j : ℤ) : B t j ≤ 1 := (div_le_one (pos ht _)).mpr (bound ht _)

theorem B_zero (ht : 0 < t) : B t 0 = 1 := div_self (pos ht _).ne'

theorem B_step (ht : 0 < t) (j : ℤ) : (1-1/t)*B t j ^ 2 ≤ B t (j+1) := by
  unfold B
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by have := pos ht 0; positivity) (pos ht 0)]
  have h := (log_bound ht j).trans (mul_le_mul_of_nonneg_right (bound ht _) (pos ht _).le)
  linarith only [mul_le_mul_of_nonneg_right h (pos ht 0).le]

theorem B_limit (j : ℤ) : Tendsto (fun t : ℝ => B t j) atTop (𝓝 1) := by
  suffices ∀ n : ℕ, Tendsto (fun t : ℝ => B t n) atTop (𝓝 1) by
    rcases le_total 0 j with h|h
    · simpa only [Int.toNat_of_nonneg h] using this j.toNat
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr h),B,even] using this (-j).toNat
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (B_zero ht).symm)
  | succ n ih =>
    simp only [Nat.cast_add_one]
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
      tendsto_inv_atTop_zero).mul (ih.pow 2)
    rw [sub_zero,one_pow,one_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => by simpa only [one_div] using B_step ht n)
      ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => B_le ht _)

def core (t r : ℝ) (j : ℤ) := I t j * B r j ^ 2

def blend (t r a : ℝ) (j : ℤ) := core t r j + (if j = 0 then a*I t 0 else 0)

theorem core_pos (ht : 0 < t) (hr : 0 < r) (j : ℤ) : 0 < core t r j :=
  mul_pos (pos ht _) (sq_pos_of_pos (B_pos hr _))

theorem core_bound (ht : 0 < t) (hr : 0 < r) (j : ℤ) : core t r j ≤ I t j :=
  mul_le_of_le_one_right (pos ht _).le (pow_le_one₀ (B_pos hr _).le (B_le hr _))

theorem blend_pos (ht : 0 < t) (hr : 0 < r) (ha : 0 ≤ a) (j : ℤ) : 0 < blend t r a j :=
  add_pos_of_pos_of_nonneg (core_pos ht hr _) (by split <;> first | exact mul_nonneg ha (pos ht _).le | exact le_rfl)

theorem core_weight (ht : 0 < t) (hr : 0 < r) : Weight (core t r) :=
  ⟨fun j => (core_pos ht hr j).le,Summable.of_nonneg_of_le
    (fun j => (core_pos ht hr j).le) (core_bound ht hr) (weight ht).sum⟩

theorem blend_weight (ht : 0 < t) (hr : 0 < r) (ha : 0 ≤ a) : Weight (blend t r a) :=
  ⟨fun j => (blend_pos ht hr ha j).le,(core_weight ht hr).sum.add
    (hasSum_ite_eq 0 (a*I t 0)).summable⟩

theorem blend_even (t r a : ℝ) (j : ℤ) : blend t r a (-j) = blend t r a j := by
  simp [blend,core,B,even]

theorem core_lower (ht : 0 < t) (hr : 1 ≤ r) (j : ℤ) :
    (1-1/t)*(1-1/r)^2*core t r j ^ 2 ≤ core t r (j-1) * core t r (j+1) := by
  have hp : 0 < r := by linarith
  have hn : 0 ≤ 1-1/r := sub_nonneg.mpr ((div_le_one hp).mpr hr)
  have hb := pow_le_pow_left₀ (mul_nonneg hn (sq_nonneg _)) (log_bound hp j) 2
  have hh := mul_le_mul (log_bound ht j) hb (sq_nonneg _)
    (mul_nonneg (pos ht _).le (pos ht _).le)
  unfold core B
  convert mul_le_mul_of_nonneg_right hh (sq_nonneg ((I r 0)⁻¹^2)) using 1 <;>
    simp only [div_eq_mul_inv] <;> ring

theorem blend_bound (ht : 0 < t) (hr : 0 < r) (ha : 0 ≤ a) (j : ℤ) :
    core t r j ≤ blend t r a j ∧ blend t r a j ≤ (1+a)*core t r j := by
  by_cases h : j = 0
  · simp only [h,blend,ite_true,core,B_zero hr,one_pow,mul_one]
    constructor <;> linarith [mul_nonneg ha (pos ht 0).le]
  simp only [blend,h,ite_false,add_zero,le_refl,true_and]
  exact le_mul_of_one_le_left (core_pos ht hr _).le (le_add_of_nonneg_right ha)

def broad (t r a : ℝ) : Prop :=
  0 < t ∧ 1 ≤ r ∧ 0 ≤ a ∧
  (1+a)^2 ≤ (1+softness)^2 * ((1-1/t)*(1-1/r)^2)

theorem gentle (h : broad t r a) : Gentle (blend t r a) := by
  obtain ⟨ht,hr,ha,hb⟩ := h
  have hp : 0 < r := by linarith
  refine ⟨blend_pos ht hp ha,fun j => ?_⟩
  calc
    _ ≤ ((1+a)*core t r j)^2 := pow_le_pow_left₀ (blend_pos ht hp ha _).le
      (blend_bound ht hp ha j).2 _
    _ ≤ (1+softness)^2 * ((1-1/t)*(1-1/r)^2*core t r j^2) := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((core_lower ht hr j).trans
      (mul_le_mul (blend_bound ht hp ha _).1 (blend_bound ht hp ha _).1
        (core_pos ht hp _).le (blend_pos ht hp ha _).le)) (sq_nonneg _)

theorem scale_exists : ∀ᶠ t : ℝ in atTop, ∀ᶠ r : ℝ in atTop, ∀ᶠ a : ℝ in 𝓝[>] 0,
    broad t r a := by
  have hl : 1 < (1+softness)^2 := by nlinarith [soft_pos]
  have h0 : Tendsto (fun t : ℝ => 1-1/t) atTop (𝓝 1) := by
    simpa [one_div] using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero
  have h1 := h0.const_mul ((1+softness)^2)
  rw [mul_one] at h1
  filter_upwards [h1.eventually (lt_mem_nhds hl),eventually_gt_atTop (0:ℝ)] with t ht ht'
  have h2 := (h0.pow 2).const_mul ((1+softness)^2*(1-1/t))
  rw [one_pow,mul_one] at h2
  filter_upwards [h2.eventually (lt_mem_nhds ht),eventually_ge_atTop (1:ℝ)] with r hr hr'
  have h3 : Tendsto (fun a : ℝ => (1+a)^2) (𝓝[>] 0) (𝓝 1) := by
    have hh : Tendsto (fun a : ℝ => (1+a)^2) (𝓝 0) (𝓝 ((1+0)^2)) :=
      ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_id).pow 2
    simpa using hh.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [h3.eventually (gt_mem_nhds hr),self_mem_nhdsWithin] with a ha ha'
  exact ⟨ht',hr',(show 0 < a from ha').le,by rw [← mul_assoc]; exact le_of_lt ha⟩

end Bessel

end Phase
end Ohmic
