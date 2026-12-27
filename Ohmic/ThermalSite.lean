module

public import Ohmic.TraceSite

/-! Site factors for the continuous-time, finite-cutoff, two-species Bose gas with a differential bath. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {k : ℕ}
    {u : Fin k → ℝ} (H : E → Finset V) (A : E → V → ℤ)

def limited (v : V) (j : Current E) := ∀ s, |divergence A j v s| ≤ 1

def bosons (d : Well) (v : V) (l : Listing E k) (u : Fin k → ℝ) :=
  if limited A v (current l) then traceSite d u l (Thin.incident H v) (rise A l v) else 1

def difference (Z : Counts k) (S : Finset (Fin k)) : ℝ := ↑(Z true S - Z false S)

def site (m : Matter) (v : V) (l : Listing E k) (u : Fin k → ℝ) :=
  bosons H A m.d v l u *
    Real.exp (-retarded m.w m.C u (difference (rise A l v)))

theorem particles_converges (hu : properTimes u) (d : Well) (B : ℕ) [NeZero B]
    (v : V) (l : Listing E k) :
    Tendsto (fun n => d.particles H A v (record l (ticks B n u))) atTop
      (𝓝 (bosons H A d v l u)) := by
  have he : (fun n => d.particles H A v (record l (ticks B n u))) =ᶠ[atTop]
      (fun n => if limited A v (current l) then d.siteSum (Thin.incident H v)
        (record l (ticks B n u)) (onCells (ticks B n u) (rise A l v)) else 1) := by
    filter_upwards [hu.sorted B] with n hn
    have he : moderate A v (record l (ticks B n u)) ↔ limited A v (current l) := by
      simp only [moderate,limited,transfer_eq (hn.layout l)]
    by_cases hl : limited A v (current l)
    · rw [Well.particles,ite_eq_left (he.mpr hl),ite_eq_left hl,level_path (hn.layout l)]
    rw [Well.particles,ite_eq_right (mt he.mp hl),ite_eq_right hl]
  refine Tendsto.congr' he.symm ?_
  unfold bosons
  by_cases h : limited A v (current l)
  · simp only [ite_eq_left h]
    exact trace_converges hu d B l _ _
  simp only [ite_eq_right h]
  exact tendsto_const_nhds

omit [DecidableEq V] in
theorem signal_path {B n : ℕ} {t : Fin k → Stamp B n} {l : Listing E k}
    (ht : distinct (layout B n k E (l,t))) (v : V) (a : Time B n) :
    (path A signal v (record l t) a:ℝ) = difference (rise A l v) (seen t a) := by
  have he : path A signal v (record l t) a =
      level A v (record l t) true a - level A v (record l t) false a := by
    simp only [path,signal_eq,level,sub_mul,sum_sub_distrib]
  rw [he,level_eq ht,level_eq ht]
  rfl

theorem site_converges {m : Matter} (hm : m.Proper) (hu : properTimes u)
    (B : ℕ) [NeZero B] (v : V) (l : Listing E k) :
    Tendsto (fun n => m.d.physical H A m.w m.C v (record l (ticks B n u))) atTop
      (𝓝 (site H A m v l u)) := by
  have he := action_converges hm.low (lt_of_le_of_lt hm.high (by norm_num)) hu
    m.C B (difference (rise A l v))
  refine (particles_converges H A hu m.d B v l).mul (he.neg.rexp.congr' ?_)
  filter_upwards [hu.sorted B] with n hn
  simp only [bath,signal_path A (hn.layout l)]

omit [DecidableEq E] in
theorem physical_bound {m : Matter} (hm : m.Proper) {B n : ℕ} [NeZero B]
    (v : V) (x : E → Stream B n) :
    m.d.physical H A m.w m.C v x ∈ Set.Icc 0 1 :=
  ⟨Well.physical_nn hm.well _ _ _ _ _ _,
    (Well.physical_le hm.well _ _ _ _ _ _).trans
      (bath_le hm.low (lt_of_le_of_lt hm.high (by norm_num)) (instant_time (NeZero.pos B) n) _ _ _)⟩

end Clock.Dyson

end Phase
end Ohmic
