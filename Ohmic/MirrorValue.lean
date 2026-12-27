module

public import Ohmic.MirrorAmplitude
public import Ohmic.MirrorDiagonal

/-! The product of the two complex phases and its diagonal restrictions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)
variable {x y : Line V M}
variable [Fintype V] (D E : Data V M)

def allowed (N : ℕ) (m : Duo V M) := Slice.sector m.1 = N ∧ Slice.sector m.2 = N

def starts (p : Line V M × Line V M) : Duo V M := (p.1.1.start,p.2.1.start)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

def value (β : ℝ) (N : ℕ) (p : Line V M × Line V M) :=
  (phased D N p.1 * phased E N p.2).re * influence s β u ρ p

def block (β : ℝ) (N : ℕ) (m : Duo V M) (p : Line V M × Line V M) :=
  if starts p = m then value s ρ u D E β N p else 0

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem start_meas (m : State V M) : MeasurableSet {x : Line V M | x.1.start = m} := by
  exact measurableSet_eq_fun ((measurable_of_countable (fun w : Ohmic.Word V M => w.start)).comp
    measurable_fst) measurable_const

variable [∀ v, IsFiniteMeasure (ρ v)]

theorem value_bm (β : ℝ) (N : ℕ) : BM (value s ρ u D E β N) := by
  have h := influenceBM (M:=M) β u ρ s
  have c := (Fourier.cb N D.β D.t D.U D.a D.θ).formTerm (Fourier.cb N E.β E.t E.U E.a E.θ) h
  have d := (Fourier.sb N D.β D.t D.U D.a D.θ).formTerm (Fourier.sb N E.β E.t E.U E.a E.θ) h
  unfold value
  simp only [Complex.mul_re,re_phased,im_phased,sub_mul]
  exact c.sub d

theorem block_bm (β : ℝ) (N : ℕ) (m : Duo V M) : BM (block s ρ u D E β N m) := by
  refine BM.ite (p:=fun p => starts p = m) ?_ (value_bm ..) (BM.const _)
  simp only [starts,Prod.ext_iff,Set.ofPred_and]
  exact ((start_meas m.1).preimage measurable_fst).inter
    ((start_meas m.2).preimage measurable_snd)

theorem product_limit (hβ : 0 ≤ β) (N : ℕ) (hx : regular x) (hy : regular y)
    (ha : allowed N (starts (x,y))) :
    Tendsto (fun n => integrand s ρ u D E β (starts (x,y)) (tape x (n+1)) (tape y (n+1)))
      atTop (𝓝 (value s ρ u D E β N (x,y))) := by
  have h := (entry_limit D hx N ha.1).mul (entry_limit E hy N ha.2)
  rw [value,mul_comm]
  exact (mass_limit s ρ u hβ hx hy).mul (Complex.continuous_re.continuousAt.tendsto.comp h)

end Ohmic.Mirror
