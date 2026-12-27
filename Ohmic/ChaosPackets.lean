module

public import Ohmic.ChaosAction
public import Ohmic.ChaosInner

/-! Number-sector Parseval identities for arbitrary finite superpositions and sources. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

theorem cut_pair (r : Source Ω) (f g : Cloud b) (n : ℕ) :
    (∫ p, cut b r (basis f) n p * cut b r (basis g) n p ∂b.μ.prod (space b n)) =
    (∫ i, shifted r f i * shifted r g i ∂b.μ) *
      ∫ x, basis f n x * basis g n x ∂space b n := by
  simp only [cut_basis,mul_mul_mul_comm (shifted r f _) _ (shifted r g _)]
  rw [← integral_prod_mul]

theorem cut_series (r : Source Ω) (f g : Cloud b) :
    HasSum (fun n => ∫ p, cut b r (basis f) n p * cut b r (basis g) n p
      ∂b.μ.prod (space b n)) (energyK r f g) := by
  unfold energyK
  exact ((pair_series f g).mul_left _).congr_fun fun n => cut_pair r f g n

variable {X : Type} [MeasurableSpace X]

theorem combine (F : Cloud b → X → ℝ) (h : ∀ f, BM (F f))
    (μ : Measure X) [IsFiniteMeasure μ] (v w : Vec (Cloud b)) :
    br (fun f g => ∫ x, F f x * F g x ∂μ) v w =
      ∫ x, lin v (fun f => F f x) * lin w (fun f => F f x) ∂μ := by
  rw [br_integral (K:=fun x f g => F f x * F g x) (fun f g => ((h f).mul (h g)).int _)]
  simp only [br_rank]

theorem packet_inner (v w : Vec (Cloud b)) :
    HasSum (fun n => ∫ x, packet v n x * packet w n x ∂space b n) (br innerK v w) := by
  have hs := br_series (K:=fun n f g => ∫ x, basis f n x * basis g n x ∂space b n)
    pair_series v w
  exact hs.congr_fun fun n => (combine (fun f => basis f n) (fun f => basis_bm f n) (space b n) v w).symm

theorem packet_energy (r : Source Ω) (v w : Vec (Cloud b)) :
    HasSum (fun n => ∫ p, cut b r (packet v) n p * cut b r (packet w) n p
      ∂b.μ.prod (space b n)) (br (energyK r) v w) := by
  have hs := br_series (K:=fun n f g => ∫ p, cut b r (basis f) n p * cut b r (basis g) n p
    ∂b.μ.prod (space b n)) (cut_series r) v w
  refine hs.congr_fun fun n => ?_
  simp only [cut_lin]
  exact (combine (fun f => cut b r (basis f) n) (fun f => cut_bm r f n)
    (b.μ.prod (space b n)) v w).symm

end Ohmic.Fock.Chaos
