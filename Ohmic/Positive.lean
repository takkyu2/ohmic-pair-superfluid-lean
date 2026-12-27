module

public import Ohmic.Packets
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Schur products and exponential series without any restriction on the label space. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

variable {X Y : Type}

structure PSD (K : Ker X) : Prop where
  symm : ∀ x y, K x y = K y x
  nn : ∀ v, 0 ≤ br K v v

theorem br_rank (f g : X → ℝ) (v w : Vec X) :
    br (fun x y => f x * g y) v w = lin v f * lin w g := by
  simp [br,lin_mul,lin_mul']

theorem br_series {K : ℕ → X → Y → ℝ} {L : X → Y → ℝ}
    (h : ∀ x y, HasSum (fun n => K n x y) (L x y)) (v : Vec X) (w : Vec Y) :
    HasSum (fun n => br (K n) v w) (br L v w) := by
  simp only [br_expand]
  exact hasSum_sum fun x _ => hasSum_sum fun y _ => ((h x y).mul_left (w y)).mul_left (v x)

theorem br_tendsto {ι : Type} {l : Filter ι} {K : ι → X → Y → ℝ} {L : X → Y → ℝ}
    (h : ∀ x y, Tendsto (fun n => K n x y) l (𝓝 (L x y))) (v : Vec X) (w : Vec Y) :
    Tendsto (fun n => br (K n) v w) l (𝓝 (br L v w)) := by
  simp only [br_expand]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    ((h x y).const_mul (w y)).const_mul (v x)

namespace PSD

variable {K L : Ker X}

theorem swap (h : PSD K) (v w : Vec X) : br K v w = br K w v := br_swap h.symm v w

theorem mat (h : PSD K) {ι : Type} [Fintype ι] (f : ι → X) :
    Matrix.PosSemidef (Matrix.of fun i j => K (f i) (f j)) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [h.symm (f j) (f i)]
  · intro c
    have hp := h.nn (∑ i, c i • ket (f i))
    rw [br_sum] at hp
    simp only [br_smul,br_sum',br_smul',br_kk] at hp
    simpa [dotProduct, Matrix.mulVec, mul_comm,Finset.mul_sum,mul_left_comm,mul_assoc] using hp

theorem of_mat (hs : ∀ x y, K x y = K y x)
    (h : ∀ {ι : Type} [Fintype ι] (f : ι → X),
      Matrix.PosSemidef (Matrix.of fun i j => K (f i) (f j))) : PSD K := by
  refine ⟨hs,fun v => ?_⟩
  have hp := (h (fun i : v.support => i.val)).dotProduct_mulVec_nonneg (fun i => v i.val)
  rw [br_expand]
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply, star_trivial,Matrix.of_apply,
    Finset.mul_sum] at hp
  have he (x : X) := Finset.sum_coe_sort v.support (fun y => v x * (K x y * v y))
  simp only [he] at hp
  rw [Finset.sum_coe_sort v.support (fun x => ∑ y ∈ v.support, v x * (K x y * v y))] at hp
  simpa only [mul_comm (K _ _) (v _)] using hp

theorem mul (h : PSD K) (g : PSD L) : PSD (fun x y => K x y * L x y) := by
  refine of_mat (fun x y => by rw [h.symm x y,g.symm x y]) ?_
  intro ι _ f
  exact (h.mat f).hadamard (g.mat f)

theorem rank (f : X → ℝ) : PSD (fun x y => f x * f y) := by
  refine ⟨fun x y => mul_comm _ _,fun v => ?_⟩
  rw [br_rank]
  exact mul_self_nonneg _

theorem zero : PSD (fun _ _ : X => (0:ℝ)) := by
  refine ⟨fun _ _ => rfl, fun v => ?_⟩
  simp [br]

theorem one : PSD (fun _ _ : X => (1:ℝ)) := by
  simpa using rank (fun _ : X => (1:ℝ))

theorem add (h : PSD K) (g : PSD L) : PSD (fun x y => K x y + L x y) := by
  refine ⟨fun x y => by rw [h.symm x y,g.symm x y], fun v => ?_⟩
  rw [br_plus]
  exact add_nonneg (h.nn v) (g.nn v)

theorem scale (h : PSD K) {a : ℝ} (ha : 0 ≤ a) : PSD (fun x y => a * K x y) := by
  refine ⟨fun x y => by rw [h.symm x y], fun v => ?_⟩
  rw [br_mul]
  exact mul_nonneg ha (h.nn v)

theorem pow (h : PSD K) (n : ℕ) : PSD (fun x y => K x y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem series {A : ℕ → Ker X} (h : ∀ n, PSD (A n))
    (he : ∀ x y, HasSum (fun n => A n x y) (K x y)) : PSD K := by
  refine ⟨fun x y => ?_, fun v => ?_⟩
  · exact (he x y).unique (by simpa only [fun n => (h n).symm x y] using he y x)
  · rw [← (br_series he v v).tsum_eq]
    exact tsum_nonneg fun i => (h i).nn v

theorem exp_sub_one (h : PSD K) : PSD (fun x y => Real.exp (K x y) - 1) := by
  refine series (A := fun n x y => (↑(n+1).factorial : ℝ)⁻¹ * K x y ^ (n+1))
    (fun n => (h.pow _).scale (by positivity)) ?_
  intro x y
  have he := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp (K x y))
  rw [← Real.exp_eq_exp_ℝ] at he
  simpa [div_eq_inv_mul] using he

theorem exp (h : PSD K) : PSD (fun x y => Real.exp (K x y)) := by
  simpa using h.exp_sub_one.add one

theorem pull (h : PSD K) (f : Y → X) : PSD (fun x y => K (f x) (f y)) :=
  of_mat (fun _ _ => h.symm _ _) (fun g => h.mat (f ∘ g))

theorem twice (h : PSD K) (v w : Vec X) :
    2 * br K v w ≤ br K v v + br K w w := by
  have hh := h.nn (v-w)
  rw [br_sub,br_sub',br_sub',h.swap w v] at hh
  linarith

theorem cs (h : PSD K) (v w : Vec X) :
    br K v w ^ 2 ≤ br K v v * br K w w := by
  have ha : ∀ t : ℝ, 0 ≤ br K v v * t^2 + (2 * br K v w) * t + br K w w := by
    intro t
    have hh := h.nn (t • v + w)
    simp only [br_add,br_add',br_smul,br_smul',h.swap w v] at hh
    linarith
  simp only [sq] at ha
  have := discrim_le_zero ha
  unfold discrim at this
  linarith

end PSD

end Fock
end Ohmic
