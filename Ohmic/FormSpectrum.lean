module

public import Ohmic.FormGraph
public import Ohmic.FormCoercive

/-! The sharp lower form bound is the least point of the real spectrum. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Ohmic.Fock.Friedrichs

open Classical

open scoped InnerProductSpace
open ContinuousLinearMap

variable {F Y : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable (J : F →L[ℝ] Y)

variable (hd : DenseRange J) (e : ℝ)

theorem below (hc : ∀ x, ‖J x‖ ≤ ‖x‖) {z : ℝ} (hz : z < e) :
    z ∉ realSpectrum (operator J hd e) := by
  obtain ⟨S,hS⟩ := shifted_equiv J hc (show z + 1 - e < 1 by linarith)
  have he (v : Y) :
      operator J hd e (onto J hd e v) - z • (onto J hd e v:Y) = S v := by
    rw [action,point,hS,sub_smul,sub_smul,add_smul,one_smul]
    abel
  intro h
  apply h
  refine ⟨(R J).comp S.symm.toContinuousLinearMap,fun y => ⟨onto J hd e (S.symm y),rfl,?_⟩,?_⟩
  · rw [he,S.apply_symm_apply]
  intro x
  obtain ⟨v,rfl⟩ := (onto J hd e).surjective x
  rw [he,point]
  exact congrArg (R J) (S.symm_apply_apply _)

theorem no_gap (hc : ∀ x, ‖J x‖ ≤ ‖x‖)
    (hs : ∀ a : ℝ, 1 < a → ∃ x : F, ‖x‖^2 < a * ‖J x‖^2) :
    e ∈ realSpectrum (operator J hd e) := by
  rintro ⟨B,_,hB⟩
  let C := ‖B‖ + 1
  have hp : 0 < C := by unfold C; positivity
  have h (y : Y) : ‖y‖ ≤ C * ‖y - R J y‖ := by
    have he := hB (onto J hd e y)
    rw [action,point,sub_smul,one_smul,
      show y + (e • R J y - R J y) - e • R J y = y - R J y by abel] at he
    calc
      ‖y‖ = ‖B (y - R J y) + (y - R J y)‖ := by rw [he,show R J y + (y - R J y) = y by abel]
      _ ≤ ‖B (y - R J y)‖ + ‖y - R J y‖ := norm_add_le ..
      _ ≤ C * ‖y - R J y‖ := by
        rw [show C = ‖B‖ + 1 from rfl,add_mul,one_mul]
        exact add_le_add (B.le_opNorm _) le_rfl
  obtain ⟨x,hx⟩ := hs (1+1/C^2) (by simpa using (show 0 < 1/C^2 by positivity))
  have he := pow_le_pow_left₀ (norm_nonneg _) (h (J x)) 2
  rw [mul_pow] at he
  have hl := he.trans (mul_le_mul_of_nonneg_left (residual J hc x) (sq_nonneg C))
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul,← sub_lt_iff_lt_add',
    lt_div_iff₀ (by positivity : 0 < C^2)] at hx
  linarith only [hx,hl]

theorem least (hc : ∀ x, ‖J x‖ ≤ ‖x‖)
    (hs : ∀ a : ℝ, 1 < a → ∃ x : F, ‖x‖^2 < a * ‖J x‖^2) :
    IsLeast (realSpectrum (operator J hd e)) e :=
  ⟨no_gap J hd e hc hs,fun _ hz => le_of_not_gt fun h => below J hd e hc h hz⟩

end Ohmic.Fock.Friedrichs
