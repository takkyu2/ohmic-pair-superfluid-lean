module

public import Ohmic.BoseSector
public import Ohmic.PairOrder

/-! Normalized Bose pair and single correlators expressed by the initial-state trace. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open QXY.Dipole
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter} {k : ℕ}

def ratio (m : Matter) (q : V × Bool → ℤ) := mass H A m q / mass H A m 0

def pairCorr (m : Matter) (x y : V) := ratio H A m (duo (dip x y))

def singleCorr (m : Matter) (s : Bool) (x y : V) := ratio H A m (one s (dip x y))

theorem partition (hw : Wires H A) (hm : m.Proper) :
    mass H A m 0 = normal V m * Z H A m := by
  simp only [mass,term_eq H A hw hm zero_source,add_zero,tsum_mul_left,Z,closedMass]

theorem partition_pos (hw : Wires H A) (hm : m.Proper) : 0 < mass H A m 0 := by
  rw [partition H A hw hm]
  exact mul_pos (normal_pos hm) (Z_pos H A hm)

theorem ratio_eq (hw : Wires H A) (hm : m.Proper) {q : V × Bool → ℤ} (hq : support q) :
    ratio H A m q = openMass H A m q / Z H A m := by
  rw [ratio,partition H A hw hm]
  simp only [mass,term_eq H A hw hm hq,tsum_mul_left,
    mul_div_mul_left _ _ (normal_pos hm).ne',openMass,atCharge]

omit [Fintype V] in
theorem dip_le (x y v : V) : |dip x y v| ≤ 1 := by
  unfold dip
  split_ifs <;> norm_num

theorem pair_eq (hw : Wires H A) (hm : m.Proper) (x y : V) :
    pairCorr H A m x y = pair H A m (dip x y) :=
  ratio_eq H A hw hm (q:=duo (dip x y)) fun i => dip_le x y i.1

theorem single_eq (hw : Wires H A) (hm : m.Proper) (s : Bool) (x y : V) :
    singleCorr H A m s x y = single H A m s (dip x y) := by
  refine ratio_eq H A hw hm (q:=one s (dip x y)) fun i => ?_
  rw [one]
  split
  · exact dip_le ..
  norm_num

end Micro

end Clock.Dyson

end Phase
end Ohmic
