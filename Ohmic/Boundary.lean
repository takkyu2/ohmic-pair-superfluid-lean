module

public import Ohmic.Growth
public import Ohmic.Domination
public import Ohmic.SpinShift

/-! Non-binding from separate-source domination with no frequency gap or moment condition. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Bare

open Classical Net

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω}
  {J : V → V → ℝ} {t u v z : ℝ}

open Spin Flow Laplace

variable {r : V → Source Ω}
    (hp : ∀ i x, 0 ≤ r i x) (hb : ∀ i j, 2 * (∫ x, r i x * r j x ∂b.μ) ≤ u * point i j)
    (h : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (he : (solo r J).bottom b t 0 ≤ 0)

include hp hb h hs he

theorem power_bound (ht : 0 ≤ t) {s : NNReal} (hτ : τ s*t*Spin.scale J ≤ 1)
    (i j : V × V) (f g : Cloud b) :
    Rate ((twin r J).step b t u s) ((1 - τ s*(solo r J).bottom b t 0)^2)
      (node i f) (node j g) := by
  let c := 1 - τ s*(solo r J).bottom b t 0
  have hc : 0 < c := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (τ_nn s) he).trans_lt
    zero_lt_one)
  have hr := solo_control r hs
  have ho (k l : V) (a d : Cloud b) (n : ℕ) :
      (solo r J).elem t 0 s n k l a d ≤ (size (node k a) + size (node l d))*c^n :=
    (le_abs_self _).trans ((step_sym hr t 0 s).elements (step_nn hr ht hτ) hc
      (step_upper hr ht le_rfl he s) _ _ _)
  obtain ⟨a,d,hf⟩ := split_cloud f
  obtain ⟨v,w,hg⟩ := split_cloud g
  refine ⟨(size (node i.1 a) + size (node j.1 v)) *
    (size (node i.2 d) + size (node j.2 w)),fun n => ?_⟩
  change |(twin r J).elem t u s n i j f g| ≤ _
  rw [abs_of_nonneg (elem_nn (twin_control r hs) (twin_nn r h) ht u s n i j f g)]
  refine (dominates hp hb h hs ht hf hg s n i j).trans ?_
  refine (mul_le_mul (ho _ _ _ _ _) (ho _ _ _ _ _) (elem_nn hr h ht ..)
    ((elem_nn hr h ht ..).trans (ho _ _ _ _ _))).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,← pow_mul,Nat.mul_comm,pow_mul]

theorem comparison [Nonempty V] (ht : 0 ≤ t) (hu : 0 ≤ u) :
    pairBinding b r J t u ≤ 0 := by
  apply sub_nonpos.mpr
  apply transfer_lower (twin_control r hs) hu
  have hh := (τ_tendsto.mul_const t).mul_const (Spin.scale J)
  rw [zero_mul,zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with s hτ
  have hc : 0 < 1 - τ s * (solo r J).bottom b t 0 :=
    sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (τ_nn s) he).trans_lt zero_lt_one)
  exact rate_bound (step_sym (twin_control r hs) t u s) (sq_pos_of_pos hc)
    (power_bound hp hb h hs he ht (le_of_lt hτ))

end Ohmic.Fock.Bare
