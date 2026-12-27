module

public import Ohmic.ChordLimit

/-! An exact nonnegative charge expansion for the difference of two twisted means. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {A I : Type} [Fintype I] {w : A → ℝ} {D : A → I → ℤ} {m : A → ℤ}
    {k : ℕ} {p : Extended I k → ℝ}

def point (p : Extended I k → ℝ) (b : Mesh k) := mean (fun θ => p (θ,b))

theorem project_point (h : Weight w)
    (he : Expansion p w (fun a => withCut k (D a) (m a))) (b : Mesh k) :
    HasSum (fun a => w a * scope D k a * cs ((Phase.root k)^(m a)) b) (point p b) := by
  let χ := fun a => harmonic k (D a)
  let f := fun a => (Phase.root k)^(m a)
  have ht := char_total (h.mask (fun a => χ a = 1)) f b
  have hs : HasSum (fun a => ((w a * scope D k a:ℝ):ℂ) * f a b) (point p b:ℂ) := by
    suffices heq : ∑' a, ((w a * scope D k a:ℝ):ℂ) * f a b = (point p b:ℂ) by
      rw [← heq]; exact ht.hasSum
    rw [point,mean_cast]
    have hm (θ) : (p (θ,b):ℂ) = ∑' a, ((w a:ℂ) * f a b) * χ a θ := by
      rw [← (he (θ,b)).tsum_eq]
      exact tsum_congr fun a => by rw [withCut_at,mul_comm (harmonic k (D a) θ),← mul_assoc]
    simp only [hm]
    rw [Phase.avg_sum _ _ (char_total h f b)]
    exact tsum_congr fun a => by rw [Complex.ofReal_mul,mul_right_comm]; rfl
  simpa [cs,Function.comp_def,f] using hs.map Complex.reCLM.toAddMonoidHom Complex.continuous_re

def loss (p : Extended I k → ℝ) := (point p 0 - point p 1) / increment k

theorem loss_sum (h : Weight w) (he : Expansion p w (fun a => withCut k (D a) (m a)))
    (hk : 0 < k) : HasSum (spectrum w D m k) (loss p) := by
  refine (((project_point h he 0).sub (project_point h he 1)).div_const (increment k)).congr_fun ?_
  intro a
  have he' : cs ((Phase.root k)^(m a)) 0 = 1 := by simp [cs,AddChar.map_zero_eq_one]
  rw [he',← mul_sub,chord_exact,mul_assoc,div_eq_mul_inv,spectrum]
  field_simp [(increment_pos hk).ne']

theorem loss_nn (h : Weight w) (he : Expansion p w (fun a => withCut k (D a) (m a)))
    (hk : 0 < k) : 0 ≤ loss p :=
  (tsum_nonneg (spectrum_nn h D m k)).trans_eq (loss_sum h he hk).tsum_eq

theorem point_le (h : Weight w) (he : Expansion p w (fun a => withCut k (D a) (m a)))
    (hk : 0 < k) : point p 1 ≤ point p 0 :=
  by
    have hs := loss_nn h he hk
    rw [loss,le_div_iff₀ (increment_pos hk),zero_mul] at hs
    exact sub_nonneg.mp hs

end Clock.Dyson

end Phase
end Ohmic
