module

public import Ohmic.PlanarPair

/-! Linearity and positivity of the normalized closed-sector average on exponential tests. -/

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
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter} {f g : Current E → ℝ}

omit [Fintype E] in
theorem observable.const (r : ℝ) : observable (E:=E) (fun _ => r) :=
  .bounded (abs_nonneg r) fun _ => le_rfl

omit [Fintype E] in
theorem observable.scale (hf : observable f) (r : ℝ) :
    observable (fun z => r * f z) := (observable.const r).mul hf

omit [Fintype E] in
theorem observable.add (hf : observable f) (hg : observable g) :
    observable (fun z => f z + g z) := by
  obtain ⟨c,r,hc,hr,h⟩ := hf
  obtain ⟨d,s,hd,hs,k⟩ := hg
  refine ⟨c+d,r+s,by positivity,by positivity,fun a => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans ((add_le_add (h a) (k a)).trans
    (by gcongr <;> linarith))

omit [Fintype E] in
theorem observable.sq (hf : observable f) : observable (fun z => f z ^ 2) := by
  simpa only [pow_two] using hf.mul hf

omit [DecidableEq V] in
theorem observable.closed_test (hf : observable f) : observable (closed A f) :=
  (observable.mask (fun z => balance A z = 0)).mul hf

theorem expect_mul (m : Matter) (r : ℝ) (f : Current E → ℝ) :
    expect H A m (fun z => r * f z) = r * expect H A m f := by
  rw [expect,expect,thermal,thermal,← mul_div_assoc,← tsum_mul_left]
  congr 1
  exact tsum_congr fun a => by unfold closed; ring

theorem expect_add (hm : m.Proper) (hf : observable f) (hg : observable g) :
    expect H A m (fun z => f z + g z) = expect H A m f + expect H A m g := by
  rw [expect,expect,expect,thermal,thermal,thermal,← add_div,
    ← ((hf.closed_test A).sum H A hm).tsum_add ((hg.closed_test A).sum H A hm)]
  simp only [closed,mul_add]

theorem expect_mono (hm : m.Proper) (hf : observable f) (hg : observable g)
    (h : ∀ z, balance A z = 0 → f z ≤ g z) : expect H A m f ≤ expect H A m g := by
  apply div_le_div_of_nonneg_right _ (Z_pos H A hm).le
  apply Summable.tsum_le_tsum _ ((hf.closed_test A).sum H A hm) ((hg.closed_test A).sum H A hm)
  intro a
  apply mul_le_mul_of_nonneg_left _ (p_weight H A hm |>.nn a)
  by_cases he : balance A (j a) = 0
  · exact mul_le_mul_of_nonneg_left (h _ he) (bit_nn _)
  simp [closed,bit,he]

theorem expect_nonneg (hm : m.Proper) (hf : ∀ z, 0 ≤ f z) :
    0 ≤ expect H A m f :=
  div_nonneg (tsum_nonneg fun a => mul_nonneg ((p_weight H A hm).nn a)
    (mul_nonneg (bit_nn _) (hf _))) (Z_pos H A hm).le

theorem expect_one (hm : m.Proper) : expect H A m (fun _ => 1) = 1 := by
  rw [expect,div_eq_iff (Z_pos H A hm).ne',one_mul]
  simp only [thermal,closed,mul_one,Z,closedMass,D]

theorem expect_congr (m : Matter) (h : ∀ z, balance A z = 0 → f z = g z) :
    expect H A m f = expect H A m g := by
  have he : closed A f = closed A g := by
    funext z
    by_cases hz : balance A z = 0
    · rw [closed,closed,h z hz]
    simp [closed,bit,hz]
  rw [expect,expect,he]

end Clock.Dyson

end Phase
end Ohmic
