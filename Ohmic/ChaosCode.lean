module

public import Ohmic.ChaosNorm
public import Ohmic.ChaosSum

/-! The coherent span inside the Hilbert space with one plus free energy as weight. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

def lift (b : Reservoir Ω) (X : Wave Ω) (p : Sample Ω) :=
  √(weight b p.1 p.2) * X p.1 p.2

theorem lift_at (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) (x : Fin n → Ω) :
    lift b X (append n x) = √(weight b n x) * X n x := rfl

theorem lifted_sq (b : Reservoir Ω) (X : Wave Ω) (n : ℕ) (x : Fin n → Ω) :
    lift b X (append n x) ^ 2 = weight b n x * X n x ^ 2 := by
  rw [lift_at,mul_pow,Real.sq_sqrt (weight_pos ..).le]

theorem lift_meas (v : Vec (Cloud b)) : Measurable (lift b (packet v)) :=
  sample_meas fun n => (weight_meas b n).sqrt.mul (packet_bm v n).meas

theorem lift_lp (v : Vec (Cloud b)) : MemLp (lift b (packet v)) 2 (joined b) := by
  apply (memLp_two_iff_integrable_sq (lift_meas v).aestronglyMeasurable).mpr
  refine joined_int ((lift_meas v).pow_const 2) (fun n => ?_) ?_
  · simpa only [lifted_sq] using weighted_int v n
  simpa only [lifted_sq,abs_mul,abs_pow,sq_abs,abs_of_pos (weight_pos ..)] using (weighted_sum v).summable

abbrev Room (b : Reservoir Ω) := Lp ℝ 2 (joined b)

def place (b : Reservoir Ω) : Vec (Cloud b) →ₗ[ℝ] Room b where
  toFun v := (lift_lp v).toLp _
  map_add' v w := by
    have h : lift b (packet (v+w)) = lift b (packet v) + lift b (packet w) := by
      ext
      simp [lift,packet,mul_add]
    exact ((lift_lp (v+w)).toLp_congr ((lift_lp v).add (lift_lp w))
      (EventuallyEq.of_eq h)).trans ((lift_lp v).toLp_add (lift_lp w))
  map_smul' c v := by
    have h : lift b (packet (c • v)) = c • lift b (packet v) := by
      ext
      simp [lift,packet,mul_left_comm,smul_eq_mul]
    exact ((lift_lp (c • v)).toLp_congr ((lift_lp v).const_smul c)
      (EventuallyEq.of_eq h)).trans (MemLp.toLp_const_smul c (lift_lp v))

theorem place_ae (v : Vec (Cloud b)) :
    ⇑(place b v) =ᵐ[joined b] lift b (packet v) := (lift_lp v).coeFn_toLp

end Ohmic.Fock.Chaos
