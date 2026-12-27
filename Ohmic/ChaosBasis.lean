module

public import Ohmic.Cloud
public import Mathlib.MeasureTheory.Integral.Pi

/-! Boson sectors in orthonormal coordinates over the reorganization measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

abbrev Wave (Ω : Type) := ∀ n : ℕ, (Fin n → Ω) → ℝ

def space (b : Reservoir Ω) (n : ℕ) : Measure (Fin n → Ω) := Measure.pi fun _ => b.μ

instance finite (b : Reservoir Ω) (n : ℕ) : IsFiniteMeasure (space b n) := by
  unfold space
  infer_instance

def one (f : Cloud b) (i : Ω) := f i / √(b.ω i)

def scale (f : Cloud b) (n : ℕ) := exp (-(cov f f)/2) / √(n.factorial:ℝ)

def basis (f : Cloud b) : Wave Ω := fun n x => scale f n * ∏ j, one f (x j)

def packet (v : Vec (Cloud b)) : Wave Ω := fun n x => lin v fun f => basis f n x

def cut (b : Reservoir Ω) (r : Source Ω) (X : Wave Ω) (n : ℕ)
    (p : Ω × (Fin n → Ω)) : ℝ :=
  √(b.ω p.1) * √(n+1:ℝ) * X (n+1) (Fin.cons p.1 p.2) + r p.1 * X n p.2

theorem pair_one (f g : Cloud b) (i : Ω) :
    one f i * one g i = (b.ω i)⁻¹ * f i * g i := by
  rw [one,one,div_mul_div_comm,← sq,Real.sq_sqrt (b.pos i).le,div_eq_mul_inv]
  ring

theorem one_bm (f : Cloud b) : BM (one f) := by
  have hm : Measurable (one f) := f.bm.meas.div b.meas.sqrt
  obtain ⟨c,hc,ht⟩ := (f.reg.mul f.bm).bound
  refine ⟨hm,c+1,by positivity,fun i => ?_⟩
  have hi : (one f i)^2 ≤ c := by
    rw [sq,pair_one]
    exact (le_abs_self _).trans (ht i)
  exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)

theorem basis_bm (f : Cloud b) (n : ℕ) : BM (basis f n) :=
  (BM.const _).mul (BM.prod univ (fun i _ => (one_bm f).comp (measurable_pi_apply i)))

theorem symmetric (f : Cloud b) (n : ℕ) (x : Fin n → Ω) (e : Equiv.Perm (Fin n)) :
    basis f n (x ∘ e) = basis f n x := by
  unfold basis
  exact congrArg (_ * ·) (Equiv.prod_comp e fun i => one f (x i))

end Ohmic.Fock.Chaos
