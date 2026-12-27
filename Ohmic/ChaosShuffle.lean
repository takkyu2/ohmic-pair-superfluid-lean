module

public import Ohmic.ChaosCode

/-! Coordinate permutations preserving the joined measure and the weighted coherent vectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

abbrev Shuffle := ∀ n : ℕ, Equiv.Perm (Fin n)

def rotate (e : Shuffle) (p : Sample Ω) : Sample Ω := append p.1 (p.2 ∘ e p.1)

theorem rotate_at (e : Shuffle) (n : ℕ) (x : Fin n → Ω) :
    rotate e (append n x) = append n (reindex Ω (e n) x) := by
  rw [reorder]
  rfl

theorem rotate_meas (e : Shuffle) : Measurable (rotate (Ω:=Ω) e) := by
  apply sample_meas
  intro n
  simp only [rotate_at]
  exact (append_meas _).comp (reindex Ω _).measurable

theorem rotate_mp (b : Reservoir Ω) (e : Shuffle) :
    MeasurePreserving (rotate e) (joined b) (joined b) := by
  refine ⟨rotate_meas e,?_⟩
  ext s hs
  rw [Measure.map_apply (rotate_meas _) hs,joined,Measure.sum_apply _ ((rotate_meas e) hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (append_meas n) ((rotate_meas _) hs),
    Measure.map_apply (append_meas n) hs]
  have he : append (Ω:=Ω) n ⁻¹' (rotate e ⁻¹' s) =
      (reindex Ω (e n)) ⁻¹' (append n ⁻¹' s) := by
    ext
    simp only [Set.mem_preimage,rotate_at]
  rw [he,← Measure.map_apply (reindex Ω _).measurable ((append_meas _) hs),(mp b _).map_eq]

theorem lift_rotate (v : Vec (Cloud b)) (e : Shuffle) (p : Sample Ω) :
    lift b (packet v) (rotate e p) = lift b (packet v) p := by
  rcases p with ⟨n,x⟩
  change √(weight b n (x ∘ e n)) * packet v n (x ∘ e n) =
    √(weight b n x) * packet v n x
  rw [weight_reorder,packet_symm v n]

end Ohmic.Fock.Chaos
