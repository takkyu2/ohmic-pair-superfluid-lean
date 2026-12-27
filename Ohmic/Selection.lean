module

public import Ohmic.Balance
public import Ohmic.GridCurrent

/-! The extra phase selects exactly zero net crossing when averaged on a refining mesh. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {X I A : Type} [AddCommGroup X] [Fintype X] [Fintype I]

theorem projected {p : X → ℝ} {w : A → ℝ} {χ : A → Ch X}
    (h : Weight w) (he : Expansion p w χ) :
    mean p = ∑' a, w a * bit (χ a = 1) := by
  apply Complex.ofReal_injective
  rw [mean_cast,Complex.ofReal_tsum]
  simp only [← fun x => (he x).tsum_eq,Complex.ofReal_mul]
  exact avg_sum _ _ (Summable.of_norm_bounded h.sum (fun a =>
    by rw [Complex.norm_real,Real.norm_of_nonneg (h.nn _)]))

abbrev Extended (I : Type) (k : ℕ) := (I → Mesh k) × Mesh k

def withCut (k : ℕ) (u : I → ℤ) (m : ℤ) : Ch (Extended I k) :=
  (harmonic k u).compAddMonoidHom (AddMonoidHom.fst _ _) *
    ((root k)^m).compAddMonoidHom (AddMonoidHom.snd _ _)

theorem withCut_at (k : ℕ) (u : I → ℤ) (m : ℤ) (θ : I → Mesh k) (a : Mesh k) :
    withCut k u m (θ,a) = harmonic k u θ * ((root k)^m) a := rfl

theorem noCut (k : ℕ) (u : I → ℤ) (m : ℤ) (θ : I → Mesh k) :
    withCut k u m (θ,0) = harmonic k u θ := by
  rw [withCut_at,AddChar.map_zero_eq_one,mul_one]

theorem cut_trivial (k : ℕ) (u : I → ℤ) (m : ℤ) :
    withCut k u m = 1 ↔ harmonic k u = 1 ∧ (m : Mesh k) = 0 := by
  constructor
  · intro h
    refine ⟨AddChar.ext _ _ fun x => ?_, root_trivial.mp (AddChar.ext _ _ fun a => ?_)⟩
    · rw [← noCut k u m x,h,one_apply,one_apply]
    · have he := congrArg (fun χ : Ch (Extended I k) => χ (0,a)) h
      simpa only [withCut_at,AddChar.map_zero_eq_one,one_mul,one_apply] using he
  rintro ⟨h,h'⟩
  apply AddChar.ext
  rintro ⟨θ,a⟩
  rw [withCut_at,h,root_trivial.mpr h',one_apply,one_apply,one_apply,one_mul]

variable {w : A → ℝ} {D : A → I → ℤ} {m : A → ℤ}
  {p : (k : ℕ) → Extended I k → ℝ}

def closedMass (w : A → ℝ) (D : A → I → ℤ) := ∑' a, w a * bit (D a = 0)

def nonzeroMass (w : A → ℝ) (D : A → I → ℤ) (m : A → ℤ) :=
  ∑' a, w a * bit (D a = 0) * bit (m a ≠ 0)

theorem choose_zero (h : Weight w)
    (he : ∀ k, Expansion (p k) w (fun a => withCut k (D a) (m a))) :
    Tendsto (fun k => mean (fun θ => p k (θ,0))) atTop (𝓝 (closedMass w D)) := by
  have hh (k) : Expansion (fun θ => p k (θ,0)) w (fun a => harmonic k (D a)) := by
    intro θ
    simpa only [noCut] using he k (θ,0)
  simp only [fun k => projected h (hh k)]
  apply tendsto_tsum_of_dominated_convergence h.sum
  · intro a
    exact tendsto_const_nhds.congr' ((harmonic_event (D a)).mono fun k hk => by simp [hk])
  exact .of_forall fun k a => by
    rw [Real.norm_of_nonneg (mul_nonneg (h.nn _) (bit_nn _))]
    exact mul_le_of_le_one_right (h.nn _) (bit_le _)

theorem choose_nonzero (h : Weight w)
    (he : ∀ k, Expansion (p k) w (fun a => withCut k (D a) (m a))) :
    Tendsto (fun k => mean (fun θ => p k (θ,0)) - mean (p k))
      atTop (𝓝 (nonzeroMass w D m)) := by
  have H : Tendsto (fun k => mean (p k)) atTop
      (𝓝 (∑' a, w a * bit (D a = 0 ∧ m a = 0))) := by
    simp only [fun k => projected h (he k)]
    apply tendsto_tsum_of_dominated_convergence h.sum
    · intro a
      apply tendsto_const_nhds.congr'
      filter_upwards [harmonic_event (D a),cast_event (m a)] with k hk hl
      simp [cut_trivial,hk,hl]
    exact .of_forall fun k a => by
      rw [Real.norm_of_nonneg (mul_nonneg (h.nn _) (bit_nn _))]
      exact mul_le_of_le_one_right (h.nn _) (bit_le _)
  have hl := (choose_zero h he).sub H
  unfold closedMass at hl
  rw [← ((h.mask _).sum.tsum_sub (h.mask _).sum)] at hl
  convert hl using 2
  exact tsum_congr fun a => by by_cases hm : m a = 0 <;> simp [bit,hm]

end Phase
end Ohmic
