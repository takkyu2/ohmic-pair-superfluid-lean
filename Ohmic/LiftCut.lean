module

public import Ohmic.LiftPair

/-! The microscopic common current winds with at least the comparison probability. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {H : E → Finset V} {A : E → V → ℤ} {m : Matter} {c : Scheme m} {q : ℝ}

def moving (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (a : E → ℤ) :=
  nonzeroMass (p H A m) (D A) (fun i => together a (j i))

def twisted (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (a : E → ℤ) (k : ℕ) :=
  characteristic H A m (threaded A a k true) (threaded A a k false)

theorem twisted_expansion (H : E → Finset V) (A : E → V → ℤ) (hm : m.Proper)
    (a : E → ℤ) (k : ℕ) :
    Expansion (twisted H A m a k) (p H A m)
      (fun i => withCut k (D A i) (together a (j i))) := by
  simpa only [twisted,D,phase_cut] using
    characteristic_expansion H A hm (threaded A a k true) (threaded A a k false)

theorem compare_move (hc : c.works q) (hw : Wires H A) (a : E → ℤ) :
    Z H A m * Planar.wound c.s.w A a ≤ partition c.s.w A * moving H A m a := by
  have hp := p_weight H A hc.proper
  have he := twisted_expansion H A hc.proper a
  let A' := fun e => duo (A e)
  have h : Z H A m * Planar.wound c.s.w A' a ≤ partition c.s.w A' * moving H A m a := by
    refine le_of_tendsto_of_tendsto ((choose_zero hp he).mul (cut_paid c.s.wt c.s.sym A' a))
      ((cut_mass c.s.wt c.s.sym A' a).mul (choose_nonzero hp he)) ?_
    filter_upwards [hc.2.2] with k hk
    have ht := compare_angles hc hw hk (threaded A a k true) (threaded A a k false)
      (cut_exponent k) (meshCut (V × Bool) k)
    simp only [threaded_pair] at ht
    exact ht
  unfold A' at h
  rw [duo_winding,duo_partition] at h
  exact h

theorem compare_motion (hc : c.works q) (hw : Wires H A) (a : E → ℤ) :
    Planar.wound c.s.w A a / partition c.s.w A ≤ moving H A m a / Z H A m := by
  rw [div_le_div_iff₀ (partition_pos c.s.wt (c.s.heavy _) A) (Z_pos H A hc.proper),
    mul_comm,mul_comm (moving ..)]
  exact compare_move hc hw a

end Clock.Dyson

end Phase
end Ohmic
