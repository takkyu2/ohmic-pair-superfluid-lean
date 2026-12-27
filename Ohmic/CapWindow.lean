module

public import Ohmic.FixedHamiltonian

/-! Raising the well minimum and the cutoff together while keeping the scaled static cost bounded. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock

open Classical

open QXY QXY.Ray QXY.Dipole

def Matter.atCap (m : Matter) (n : ℕ) : Matter := {m with d := {m.d with ν := n}}

variable {d : Well} {m : Matter} {c : Scheme m} {n : ℕ} {v η q U : ℝ}

theorem Well.Window.enlarge {D : ℕ} (h : d.Window D v η) (hn : d.ν ≤ n)
    (hu : 0 < U) (hU : U*n^2 ≤ d.U*d.ν^2) :
    ({d with ν := n, U := U} : Well).Window D v η := by
  obtain ⟨H,hH,hν,hx⟩ := h.enough
  refine ⟨⟨h.proper.room.trans hn,h.proper.warm,hu,hU.trans_lt h.proper.small⟩,
    h.vpos,h.vle,H,hH.trans (Nat.succ_le_succ hn),?_,hx.trans ?_⟩
  · change (H:ℝ)+D+v^2*n ≤ n
    have hh : v^2 ≤ 1 := pow_le_one₀ h.vpos h.vle
    have hle : (d.ν:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hν,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hle)]
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hU)) (sq_nonneg _))
      (sq_nonneg _)

theorem Scheme.works.enlarge (h : c.works q) (hn : m.d.ν ≤ n)
    (hu : 0 < U) (hU : U*n^2 ≤ m.d.U*m.d.ν^2) :
    (c.transport ((m.atCap n).withU U)).works q := by
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2] with k hk
  filter_upwards [hk] with t ht
  have hf := ht.fixed
  exact ⟨⟨hf.room,hf.cutoff,hf.weight.enlarge hn hu hU,hf.prices,hf.cover,
    hf.power,hf.small,hf.tiny,hf.gap,hf.odds⟩,ht.time,ht.ready⟩

theorem Matter.small_hopping (p : Matter) :
    Filter.Tendsto (fun n => (p.atCap n).hopping / p.w) atTop (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul
    (p.J * strong p.b)).div_const p.w
  simpa only [hopping,atCap,div_eq_mul_inv,Pi.inv_apply,mul_zero,zero_mul] using h

end Ohmic.Phase.Clock
