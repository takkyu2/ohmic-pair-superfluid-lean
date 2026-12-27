module

public import Ohmic.Height

/-! On all amplitude-supported edges the site occupation excursion is bounded independently of the current. -/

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

variable {B n K : ℕ} {E V : Type} [Fintype E] [DecidableEq V]
    {H : E → Finset V} {A : E → V → ℤ} {v : V} {x : E → Stream B n}

def moderate (A : E → V → ℤ) (v : V) (x : E → Stream B n) :=
  ∀ s, |transfer A s x v| ≤ 1

omit [DecidableEq V] in
theorem moderate_rev :
    moderate A v (back ∘ x) ↔ moderate A v x := by
  simp [moderate,transfer_rev]

omit [Fintype E] [DecidableEq V] in
theorem UnitEnds.abs (he : UnitEnds H A) (e : E) (v : V) (h : v ∈ H e) :
    |A e v| = 1 := by
  have h₁ : A e v ^ 2 = 1 := by exact_mod_cast he e v h
  rcases sq_eq_one_iff.mp h₁ with h₂|h₂ <;> simp [h₂]

theorem level_lag (h : Wires H A) (hh : ∀ e ∈ Thin.incident H v, shadowing (x e) K)
    (s) (a : Time B n) :
    |level A v x s a * ↑(B*n) - transfer A s x v * ↑(elapsed a)| ≤ ↑(6*K*(B*n)) := by
  simp only [level,path,transfer,net,Function.comp_apply,incident_sum h.link,sum_mul,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  refine (sum_le_sum (g:=fun _ => (↑(K*(B*n)):ℤ)) (fun e he => ?_)).trans ?_
  · rw [mul_right_comm,mul_right_comm (flux _ _),← sub_mul,abs_mul,
      h.unit.abs e v (mem_filter.mp he).2,mul_one]
    exact hh e he s a
  rw [sum_const,nsmul_eq_mul,← Nat.cast_mul,Nat.mul_assoc 6]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (h.degree v))

variable [NeZero B]

theorem level_bound (h : Wires H A) (hh : ∀ e ∈ Thin.incident H v, shadowing (x e) K)
    (hn : 0 < n) (ht : moderate A v x) (s) (a : Time B n) :
    |level A v x s a| ≤ ↑(6*K+1) := by
  have hb : 0 < B := NeZero.pos B
  have he : |transfer A s x v * (elapsed a:ℤ)| ≤ ↑(B*n) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ elapsed a)]
    exact (mul_le_of_le_one_left (by positivity) (ht s)).trans (Int.ofNat_le.mpr (elapsed_bound _))
  have hm : (0:ℤ) < ↑(B*n) := by positivity
  apply le_of_mul_le_mul_right _ hm
  rw [← abs_of_pos hm,← abs_mul]
  have tri (u v : ℤ) : |u| ≤ |u-v|+|v| := by simpa using abs_add_le (u-v) v
  refine (tri _ (transfer A s x v * ↑(elapsed a))).trans ?_
  exact (add_le_add (level_lag h hh s a) he).trans_eq (by rw [abs_of_pos hm]; push_cast; ring)

def holeRange (K : ℕ) := 2*(6*K+1)

theorem holes_max (h : Wires H A) (hh : ∀ e ∈ Thin.incident H v, shadowing (x e) K)
    (hn : 0 < n) (ht : moderate A v x) (s m a) :
    holes (level A v x s) m a ≤ ↑(m+holeRange K) := by
  obtain ⟨z,hz⟩ := reaches (level A v x s)
  rw [holes,← hz,holeRange,Nat.cast_add,Nat.cast_mul]
  have h₁ := abs_le.mp (level_bound h hh hn ht s a)
  have h₂ := abs_le.mp (level_bound h hh hn ht s z)
  omega

end Clock

end Phase
end Ohmic
