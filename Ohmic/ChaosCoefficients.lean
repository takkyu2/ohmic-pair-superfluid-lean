module

public import Ohmic.ChaosTests
public import Ohmic.ChaosPower

/-! A vector orthogonal to the exponential vectors has vanishing diagonal tests in each sector. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

open scoped InnerProductSpace

variable {g : Room b}

def Silent (g : Room b) : Prop := ∀ v, ⟪place b v,g⟫_ℝ = 0

def residual (g : Room b) (n : ℕ) (x : Fin n → Ω) :=
  g (append n x) * √(weight b n x)

def coefficient (g : Room b) (f : Cloud b) (n : ℕ) :=
  ∫ x, g (append n x) * sampleValue f (append n x) ∂space b n

theorem Silent.compressed (h : Silent g) (f : Cloud b) : HasSum (coefficient g f) 0 := by
  have he := (product_eq g (ket f)).trans (h _)
  simp only [lift_ket,mul_left_comm _ (adjust f),integral_const_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left (exp_pos _).ne'
  have hs := joined_sum (test_integrable g f)
  rw [hz] at hs
  exact hs

theorem times_coefficient (g : Room b) (f : Cloud b) (t : ℝ) (n : ℕ) :
    coefficient g (times t f) n = t^n * coefficient g f n := by
  simp only [coefficient,times_sample,append,mul_left_comm _ (t ^ n),integral_const_mul]

theorem Silent.in_sector (h : Silent g) (f : Cloud b) (n : ℕ) :
    coefficient g f n = 0 := by
  apply powers (a:=coefficient g f)
  exact fun t _ => (h.compressed (times t f)).congr_fun fun i =>
    (times_coefficient g f t i).symm

theorem diagonal_test (g : Room b) (f : Cloud b) (n : ℕ) (x : Fin n → Ω) :
    residual g n x * (∏ i, one f (x i)) =
      √(n.factorial:ℝ) * (g (append n x) * sampleValue f (append n x)) := by
  simp only [residual,sampleValue,append]
  field_simp
  rfl

theorem diagonal_int (g : Room b) (f : Cloud b) (n : ℕ) :
    Integrable (fun x => residual g n x * ∏ i, one f (x i)) (space b n) := by
  simp only [diagonal_test]
  exact (parts_int (test_integrable g f) n).const_mul _

theorem Silent.diagonal (h : Silent g) (f : Cloud b) (n : ℕ) :
    (∫ x, residual g n x * (∏ i, one f (x i)) ∂space b n) = 0 := by
  simp only [diagonal_test,integral_const_mul]
  change √(n.factorial:ℝ) * coefficient g f n = 0
  rw [h.in_sector,mul_zero]

end Ohmic.Fock.Chaos
