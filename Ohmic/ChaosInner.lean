module

public import Ohmic.ChaosBasis

/-! Sector-by-sector scalar products of normalized exponential vectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

theorem pair_prod (f g : Cloud b) (n : ℕ) :
    (∫ x, (∏ j, one f (x j)) * (∏ j, one g (x j)) ∂space b n) = cov f g ^ n := by
  simp only [space,← Finset.prod_mul_distrib,pair_one]
  simpa only [Fintype.card_fin,cov] using
    (integral_fintype_prod_eq_pow (ι:=Fin n) (μ:=b.μ) (fun i => (b.ω i)⁻¹ * f i * g i))

theorem pair_integral (f g : Cloud b) (n : ℕ) :
    (∫ x, basis f n x * basis g n x ∂space b n) = scale f n * scale g n * cov f g ^ n := by
  unfold basis
  simp only [mul_mul_mul_comm (scale f n) _ (scale g n),integral_const_mul,pair_prod]

theorem pair_series (f g : Cloud b) :
    HasSum (fun n => ∫ x, basis f n x * basis g n x ∂space b n) (innerK f g) := by
  have he := NormedSpace.expSeries_div_hasSum_exp (cov f g)
  rw [← Real.exp_eq_exp_ℝ] at he
  rw [innerK,exp_add,sub_eq_add_neg,exp_add]
  refine (he.mul_left _).congr_fun fun n => ?_
  rw [pair_integral,scale,scale,div_mul_div_comm,← sq,Real.sq_sqrt (by positivity),neg_div]
  ring

end Ohmic.Fock.Chaos
