module

public import Ohmic.Gas

/-! Uniform exponential moments for observables on the integer currents. -/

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
    {k n : ℕ} (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def observable (f : Current E → ℝ) :=
  ∃ c r : ℝ, 0 ≤ c ∧ 0 ≤ r ∧ ∀ a : Events E, |f (j a)| ≤ c * r^a.1

def thermal (m : Matter) (f : Current E → ℝ) :=
  ∑' a, p H A m a * f (j a)

def finiteSum (m : Matter) (n : ℕ) (f : Current E → ℝ) :=
  ∑ y : m.History E n, m.weight H A y * f (flows y)

variable {f g : Current E → ℝ}

omit [Fintype E] in
theorem observable.bounded {M : ℝ} (hn : 0 ≤ M) (h : ∀ z, |f z| ≤ M) : observable f :=
  ⟨M,1,hn,zero_le_one,fun a => by simpa using h (j a)⟩

omit [Fintype E] in
theorem observable.mul (hf : observable f) (hg : observable g) :
    observable (fun z => f z * g z) := by
  obtain ⟨c,r,hc,hr,h⟩ := hf
  obtain ⟨d,s,hd,hs,H'⟩ := hg
  refine ⟨c*d,r*s,by positivity,by positivity,fun a => ?_⟩
  rw [abs_mul,mul_pow,mul_mul_mul_comm c]
  exact mul_le_mul (h a) (H' a) (abs_nonneg _) (by positivity)

omit [Fintype E] in
theorem observable.mask (F : Current E → Prop) [DecidablePred F] :
    observable (fun z => bit (F z)) :=
  .bounded zero_le_one fun _ => (abs_of_nonneg (bit_nn _)).trans_le (bit_le _)

theorem observable.dominated (hm : m.Proper) (hf : observable f) :
    ∃ g : Events E → ℝ, Summable g ∧ ∀ (w : Events E → ℝ), (∀ a,
      w a ∈ Set.Icc 0 (major (intensity m) a)) → ∀ a, ‖w a * f (j a)‖ ≤ g a := by
  obtain ⟨c,r,hc,hr,h⟩ := hf
  have := intensity_pos hm
  refine ⟨_,(major_sum (E:=E) (J:=intensity m * r) (by positivity)).mul_left c,
    fun w hw a => ?_⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw a).1]
  refine (mul_le_mul (hw a).2 (h a) (abs_nonneg _) (by unfold major; positivity)).trans_eq ?_
  simp only [major,mul_pow]
  ring

theorem observable.sum (hm : m.Proper) (hf : observable f) :
    Summable (fun a => p H A m a * f (j a)) := by
  obtain ⟨g,hg,h⟩ := hf.dominated hm
  exact .of_norm_bounded hg (h _ (p_bound H A hm))

theorem observable.sumAt [NeZero n] (hm : m.Proper) (hf : observable f) :
    Summable (fun a => pAt H A m n a * f (j a)) := by
  obtain ⟨g,hg,h⟩ := hf.dominated hm
  exact .of_norm_bounded hg (h _ (pAt_bound H A hm))

theorem observable.limit (hm : m.Proper) (hf : observable f) :
    Tendsto (fun n => ∑' a, pAt H A m (n+1) a * f (j a)) atTop (𝓝 (thermal H A m f)) := by
  obtain ⟨g,hg,h⟩ := hf.dominated hm
  exact tendsto_tsum_of_dominated_convergence hg (fun a => (p_converges H A hm a).mul_const _)
    (.of_forall fun n => h _ (pAt_bound H A hm))

end Clock.Dyson

end Phase
end Ohmic
