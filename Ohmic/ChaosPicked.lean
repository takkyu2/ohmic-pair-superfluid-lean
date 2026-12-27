module

public import Ohmic.ChaosExchange

/-! The integral of the free part on one symmetric sector. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {n : ℕ} {X : Wave Ω}

def picked (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) (i : Fin (n+1)) (x : Fin (n+1) → Ω) :=
  b.ω (x i) * X (n+1) x ^ 2

theorem picked_swap (h : Symmetric X) (i : Fin (n+1)) :
    picked b X n i = picked b X n 0 ∘ reindex Ω (Equiv.swap 0 i) := by
  funext x
  simp only [Function.comp_apply, picked, reorder, h (n+1), Equiv.swap_apply_left]

theorem free_square (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) (p : Ω × (Fin n → Ω)) :
    cut b (zero Ω) X n p ^ 2 = (n+1:ℝ) * picked b X n 0 (separate Ω n p) := by
  simp only [cut,zero,zero_mul,add_zero,picked,separate_apply,Fin.cons_zero,mul_pow,
    Real.sq_sqrt (b.pos _).le, Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
  ring

theorem picked_int (h : Symmetric X)
    (hi : Integrable (fun p => cut b (zero Ω) X n p ^ 2) (b.μ.prod (space b n)))
    (i : Fin (n+1)) : Integrable (picked b X n i) (space b (n+1)) := by
  rw [picked_swap h,(mp b _).integrable_comp_emb (reindex _ _).measurableEmbedding]
  apply ((separate_mp b n).integrable_comp_emb (separate Ω n).measurableEmbedding).mp
  have ht := hi.const_mul (n+1:ℝ)⁻¹
  simpa only [free_square,inv_mul_cancel_left₀ (by positivity : (n+1:ℝ) ≠ 0),
    Function.comp_def] using ht

theorem picked_sum (h : Symmetric X)
    (hi : Integrable (fun p => cut b (zero Ω) X n p ^ 2) (b.μ.prod (space b n))) :
    (∫ x, ∑ i, picked b X n i x ∂space b (n+1)) =
      ∫ p, cut b (zero Ω) X n p ^ 2 ∂b.μ.prod (space b n) := by
  have he (i : Fin (n+1)) : (∫ x, picked b X n i x ∂space b (n+1)) =
      ∫ x, picked b X n 0 x ∂space b (n+1) := by
    rw [picked_swap h]
    exact (mp b _).integral_comp' _
  rw [integral_finsetSum _ (fun i _ => picked_int h hi i)]
  simp only [he, Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one,
    free_square,integral_const_mul,(separate_mp b n).integral_comp']

end Ohmic.Fock.Chaos
