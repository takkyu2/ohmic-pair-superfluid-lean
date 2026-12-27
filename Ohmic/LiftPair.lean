module

public import Ohmic.Species

/-! The normalized microscopic pair correlation dominates the comparison current correlation. -/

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

def openMass (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (u : V × Bool → ℤ) :=
  atCharge (p H A m) (D A) u

def pair (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (u : V → ℤ) :=
  openMass H A m (duo u) / Z H A m

def single (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (s : Bool) (u : V → ℤ) :=
  openMass H A m (one s u) / Z H A m

def plain (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (k : ℕ) :=
  characteristic H A m (species A k true) (species A k false)

theorem plain_expansion (H : E → Finset V) (A : E → V → ℤ) (hm : m.Proper) (k : ℕ) :
    Expansion (plain H A m k) (p H A m) (fun a => harmonic k (D A a)) := by
  simpa only [plain,D,phase_pair] using
    characteristic_expansion H A hm (species A k true) (species A k false)

theorem compare_open (hc : c.works q) (hw : Wires H A) (u : V → ℤ) :
    Z H A m * corr c.s.w A u ≤ partition c.s.w A * openMass H A m (duo u) := by
  have hp := p_weight H A hc.proper
  have he := plain_expansion H A hc.proper
  let A' := fun e => duo (A e)
  have h : closedMass (p H A m) (D A) * corr c.s.w A' (duo u) ≤
      partition c.s.w A' * sourceMass (p H A m) (D A) (duo u) := by
    refine le_of_tendsto_of_tendsto ((choose_closed hp he).mul
      (spatial_pair c.s.wt c.s.sym A' (duo u)))
      ((spatial_sum c.s.wt c.s.sym A').mul (mesh_pair hp he (duo u))) ?_
    filter_upwards [hc.2.2] with k hk
    have ht := compare_angles hc hw hk (species A k true) (species A k false)
      (plain_exponent k) (meshDipole (duo u) k)
    simp only [species_pair] at ht
    exact ht
  unfold A' at h
  rw [duo_source,duo_partition,symmetric_source H A hc.proper] at h
  exact h

theorem compare_pair (hc : c.works q) (hw : Wires H A) (u : V → ℤ) :
    corr c.s.w A u / partition c.s.w A ≤ pair H A m u := by
  rw [pair,div_le_div_iff₀ (partition_pos c.s.wt (c.s.heavy _) A) (Z_pos H A hc.proper),
    mul_comm,mul_comm (openMass ..)]
  exact compare_open hc hw u

end Clock.Dyson

end Phase
end Ohmic
