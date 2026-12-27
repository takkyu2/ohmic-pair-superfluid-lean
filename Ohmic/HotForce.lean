module

public import Ohmic.HotWalk

/-! Long paths from a specific vertex or from an unspecified starting point. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {V E Ω : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {N : Ω → ℕ} {p : Ω → ℝ} {R Q : V → (E → Ω) → ℝ}

variable [Fintype V] [Fintype Ω] {F : (E → Ω) → Prop}

theorem path (h : Small H N p) (hr : Modest H N 4 R) (n : ℕ) (v : V)
    (he : ∀ x, stateWeight p R x ≠ 0 → F x → walk (ball H) n v (sleeping H N x)) :
    track p R F ≤ (1/2:ℝ)^n * part p R := by
  have hh := walk_bound h hr (ball_card (fun e => (h.ends e).le) h.degree) n v ∅
  rw [show raise H N R ∅ = R by ext; simp [raise]] at hh
  refine le_trans (sum_le_sum fun x _ => ?_) hh
  by_cases hx : stateWeight p R x = 0
  · simp [hx]
  refine mul_le_mul_of_nonneg_left (bit_mono ?_) (state_nn h.nn hr x)
  simpa [journey] using he x hx

theorem wherever (h : Small H N p) (hr : Modest H N 4 R) (n : ℕ)
    (he : ∀ x, stateWeight p R x ≠ 0 → F x → ∃ v ∈ univ, walk (ball H) n v (sleeping H N x)) :
    track p R F ≤ (Fintype.card V:ℝ)*((1/2:ℝ)^n * part p R) := by
  let G (i : V) (x : E → Ω) := walk (ball H) n i (sleeping H N x)
  have hu (i : V) := path (F:=G i) h hr n i (fun _ _ hx => hx)
  have hh := sum_le_card_nsmul univ (fun i => track p R (G i)) _ (fun i _ => hu i)
  rw [card_univ,nsmul_eq_mul] at hh
  refine le_trans ?_ hh
  unfold track
  rw [sum_comm (s:=univ (α:=V))]
  refine sum_le_sum fun x _ => ?_
  have hp := state_nn h.nn hr x
  by_cases hx : stateWeight p R x = 0
  · simp [hx]
  by_cases hf : F x
  · obtain ⟨i,hi,hg⟩ := he x hx hf
    refine le_trans ?_ (single_le_sum (f:=fun i => stateWeight p R x * bit (G i x))
      (fun _ _ => mul_nonneg hp (bit_nn _)) hi)
    exact mul_le_mul_of_nonneg_left (bit_mono (fun _ => hg)) hp
  rw [bit_false hf,mul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg hp (bit_nn _)

end Ohmic.Phase.Clock.Dyson.Hot
