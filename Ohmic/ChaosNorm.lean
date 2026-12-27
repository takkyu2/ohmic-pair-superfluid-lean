module

public import Ohmic.ChaosPicked

/-! The free form norm is the weighted sum over all sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

variable {n : ℕ} {X : Wave Ω}

def freePart (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) (x : Fin n → Ω) :=
  (∑ i, b.ω (x i)) * X n x ^ 2

theorem part_eq (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) :
    freePart b X (n+1) = fun x => ∑ i, picked b X n i x := by
  funext x
  simp only [freePart,Finset.sum_mul,picked]

theorem sector_int (v : Vec (Cloud b)) (n : ℕ) :
    Integrable (freePart b (packet v) n) (space b n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [part_eq]
    exact integrable_finsetSum _ fun i _ => picked_int (packet_symm v)
      (((cut_packet_bm (zero Ω) v n).pow 2).int _) i

theorem sector_sum (v : Vec (Cloud b)) :
    HasSum (fun n => ∫ x, freePart b (packet v) n x ∂space b n)
      (br (energyK (zero Ω)) v v) := by
  apply (hasSum_nat_add_iff' 1).mp
  have hz : (∫ x, freePart b (packet v) 0 x ∂space b 0) = 0 := by simp [freePart]
  simp only [sum_range_one,hz,sub_zero]
  refine (packet_energy (zero Ω) v v).congr_fun fun n => ?_
  rw [part_eq,picked_sum (packet_symm v) (((cut_packet_bm (zero Ω) v n).pow 2).int _)]
  simp only [sq]

theorem weighted_eq (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) (x : Fin n → Ω) :
    weight b n x * X n x ^ 2 = X n x * X n x + freePart b X n x := by
  rw [weight,freePart,add_mul,one_mul,sq]

theorem weighted_int (v : Vec (Cloud b)) (n : ℕ) :
    Integrable (fun x => weight b n x * packet v n x ^ 2) (space b n) := by
  simp only [weighted_eq]
  exact (((packet_bm v n).mul (packet_bm v n)).int _).add (sector_int v n)

theorem weighted_sum (v : Vec (Cloud b)) :
    HasSum (fun n => ∫ x, weight b n x * packet v n x ^ 2 ∂space b n)
      (br innerK v v + br (energyK (zero Ω)) v v) := by
  refine ((packet_inner v v).add (sector_sum v)).congr_fun fun n => ?_
  simp only [weighted_eq]
  exact integral_add (((packet_bm v n).mul (packet_bm v n)).int _) (sector_int v n)

end Ohmic.Fock.Chaos
