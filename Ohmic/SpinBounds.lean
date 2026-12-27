module

public import Ohmic.ReflectRate
public import Ohmic.Boundary

/-! Signed hopping and the sign boundary for a general reservoir in the original energy convention. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Spin

open Classical Net

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω}
  {J : V → V → ℝ} {t u v z : ℝ}

variable (r : V → Source Ω) [Nonempty V]

theorem reflection (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t) :
    0 ≤ pairBinding b r J t 0 := by
  let c := (twin r J).bottom b t 0 / 2
  have he : (twin r (adjust J t c)).bottom b 1 0 ≤ 0 := by
    rw [twin_adjust,rebase_edge b (twin_control r h) ht le_rfl]
    unfold c
    linarith
  rw [← pair_adjust r b h ht le_rfl c,pairBinding]
  linarith only [Reflection.infinitesimal r (sym_adjust h t c) zero_le_one he]

theorem nonbinding (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hj : ∀ i j, i ≠ j → 0 ≤ J i j) (hp : ∀ i x, 0 ≤ r i x)
    (hb : ∀ i j, 2 * (∫ x, r i x * r j x ∂b.μ) ≤ u * point i j) :
    pairBinding b r J t u ≤ 0 := by
  let c := max ((solo r J).bottom b t 0) (∑ i, |t*J i i|)
  have he : (solo r (adjust J t c)).bottom b 1 0 ≤ 0 := by
    rw [show solo r (adjust J t c) = (solo r J).rebase t c from rfl,
      rebase_edge b (solo_control r h) ht le_rfl]
    exact sub_nonpos.mpr (le_max_left ..)
  have hh (i j : V) : 0 ≤ adjust J t c i j := by
    by_cases hij : i = j
    · subst j
      have hx : - (t * J i i) ≤ c := (neg_le_abs _).trans
        ((Finset.single_le_sum (f:=fun j => |t*J j j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (le_max_right ..))
      rw [adjust,point,ite_eq_left rfl,mul_one]
      linarith only [hx]
    simpa [adjust,point,hij] using mul_nonneg ht (hj i j hij)
  rw [← pair_adjust r b h ht hu c]
  exact Bare.comparison hp hb hh (sym_adjust h t c) he zero_le_one hu

end Ohmic.Fock.Spin
