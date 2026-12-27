module

public import Ohmic.MirrorScan
public import Ohmic.MirrorTapes

/-! Product allocation for arbitrary real two-line observables. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice
open Phase.Clock.Dyson (cubeTime)

variable {V : Type} [Fintype V] {M k n : ℕ} [NeZero n]

def pairScan (m : Duo V M) (F : Tape V n → Tape V n → ℝ) (p : Line V M × Line V M) :=
  scan m.1 (fun a => scan m.2 (F a) p.2) p.1

theorem scan_expand (m : State V M) (F : Tape V n → ℝ) (x : Line V M) :
    scan m F x = ∑ i : Tape V n, scan m (fun j => if i = j then 1 else 0) x * F i := by
  by_cases h : x.1.start = m
  · by_cases hh : distinct (listAt x n) <;> simp [scan,sampled,h,hh]
  simp [scan,h]

theorem pairScan_bm (m : Duo V M) (F : Tape V n → Tape V n → ℝ) : BM (pairScan m F) := by
  have he : pairScan m F = fun p => ∑ i : Tape V n,
      scan m.1 (fun j => if i = j then 1 else 0) p.1 * scan m.2 (F i) p.2 :=
    funext fun p => scan_expand _ _ _
  rw [he]
  exact BM.sum _ fun i _ => ((scan_bm _ _).comp measurable_fst).mul
    ((scan_bm _ _).comp measurable_snd)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem pair_integral (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (m : Duo V M)
    (F : Tape V n → Tape V n → ℝ) :
    (∫ p, pairScan m F p ∂(paths V M r).prod (paths V M t)) =
      ∑ a, (r/n)^(slots a).card * ∑ b, (t/n)^(slots b).card * F a b := by
  rw [integral_prod _ ((pairScan_bm m F).int _),← scan_integral r hr m.1
    (fun a => ∑ b, (t/n)^(slots b).card * F a b)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : x.1.start = m.1
  · by_cases hh : distinct (listAt x n)
    · simp only [pairScan,scan,ite_eq_left h,sampled,ite_eq_left hh]
      exact scan_integral t ht m.2 _
    simp [pairScan,scan,sampled,h,hh]
  simp [pairScan,scan,h]

end Ohmic.Mirror
