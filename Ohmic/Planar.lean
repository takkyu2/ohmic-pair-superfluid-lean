module

public import Ohmic.Series
public import QXY.ChannelSource

/-! Unblocked current estimates for general logarithmically semiconvex bonds. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Phase

open Classical QXY QXY.Ray

namespace Planar

open QXY.Dipole Finset

variable {n : ℕ} {x : Site n} {w : ℤ → ℝ}

/-- The members are local one-dimensional properties of a bond coefficient. -/
structure Good (w : ℤ → ℝ) : Prop where
  summable : Summable w
  gentle : Gentle w

theorem blend_good {t r a : ℝ} (h : Bessel.broad t r a) :
    Good (Bessel.blend t r a) :=
  ⟨(Bessel.blend_weight h.1 (lt_of_lt_of_le zero_lt_one h.2.1) h.2.2.1).sum,
    Bessel.gentle h⟩

theorem Good.mass (h : Good w) : Weight w :=
  ⟨fun j => (h.gentle.1 j).le,h.summable⟩

def cost (h : Good w) (n : ℕ) : Medium n where
  pot _ := interpolateLog w
  soft _ := interpolateLog_soft h.gentle
  shift := 0

def layer (w : ℤ → ℝ) (D : Site n → ℝ) (z : Current n) :=
  (∏ e, w (z e)) * bit (Charges D (realFlow z))

theorem layer_weight (h : Good w) (D : Site n → ℝ) : Weight (layer w D) :=
  (weight_product (D := fun _ => ℤ) (w := fun _ : Bond n => w) (fun _ => h.mass)).mask _

theorem price_eq (h : Good w) (D : Site n → ℝ) (z : Current n) :
    (cost h n).w (realFlow z) * condition ∅ D (realFlow z) = layer w D z := by
  have hi : IntegerFlow (realFlow z) := fun e => ⟨z e,rfl⟩
  have hb : Blocked ∅ (realFlow z) := fun _ he => False.elim (he (by simp [Clear]))
  rw [condition,and_iff_right hi,and_iff_left hb,layer]
  congr 1
  rw [Medium.w,boltz,composed,Real.exp_sum]
  exact prod_congr rfl fun e _ => by
    simp only [cost,realFlow,interpolateLog_at,Real.exp_log (h.gentle.1 _)]

theorem integral_mass (h : Good w) (D : Site n → ℝ) :
    HasSum (fun v => (cost h n).w v * condition ∅ D v) (∑' z, layer w D z) :=
  (realFlow_inj.hasSum_iff (f:=fun v => (cost h n).w v * condition ∅ D v)
    (fun _ hv => not_ne_iff.mp fun hg => hv (condition_support ∅ D _ hg))).mp
    ((layer_weight h D).sum.hasSum.congr_fun fun z => price_eq h D z)

theorem prize_empty {P : Stream n} {B : ℝ} (T : Trial P B) : 1/2 ≤ prize T ∅ := by
  apply expected_prize T (A := atom ∅)
  intro s
  by_cases he : s = ∅
  · subst s; simp [atom,bit]
  simpa [atom,bit,he] using pow_nonneg rare_pos.le s.card

def offAxis (h : Good w) (i : Bool) (b : ℝ) : Zone n where
  P := loop n i
  whole := loop_integer n i
  M := cost h n
  W v := periodSum n i v + b
  rotates f v := by simp only [periodSum_add,periodSum_rot,add_zero]
  adds v := by simp only [periodSum_add,loop_unit]; ring
  budget := 8

theorem free_loop (h : Good w) (D : Site n → ℝ) (i : Bool) (b : ℝ) :
    reward 8/6 * (∑' z, layer w D z) ≤
    ∑' z, layer w D z * bit (periodSum n i (realFlow z) + b ≠ 0) := by
  let M := cost h n
  let a := condition ∅ D
  let W := fun v => periodSum n i v + b
  have hd : Density M.w a := ⟨fun _ => bit_nn _,(integral_mass h D).summable⟩
  have ht := pay_event (Z:=offAxis h i b) (around n i) hd (ring_free D i ∅)
  have hh : Function.support (fun v => M.w v * a v * bit (W v ≠ 0)) ⊆ Set.range realFlow :=
    fun v hv => condition_support ∅ D M.w (fun he => hv (by
      change M.w v * a v * _ = 0
      exact mul_eq_zero_of_left he _))
  change prize (around n i) ∅ * reward 8 * massOf M.w a ≤
    3 * ∑' v, M.w v * a v * bit (W v ≠ 0) at ht
  rw [massOf,(integral_mass h D).tsum_eq,← realFlow_inj.tsum_eq hh] at ht
  simp only [M,a,W,price_eq] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (prize_empty (around n i))
    (mul_nonneg (reward_pos 8).le (show 0 ≤ ∑' z, layer w D z from tsum_nonneg (layer_weight h D).nn))]

def bridgeAt (h : Good w) (D : Site n → ℝ) (hx : x ≠ 0) : Zone n where
  P := (route x).P
  whole := (route x).full
  M := cost h n
  W := sector D
  rotates f v := by simp [sector,rot_source]
  adds v := by simp only [sector,map_add,path_unit hx]; ring
  budget := lengthCost x

theorem mobile_bound (h : Good w) (D : Site n → ℝ) :
    Density (cost h n).w (mobile ∅ x D) := by
  let M := cost h n
  let F := fun v => M.w v * mobile ∅ x D v
  have hh : Function.support F ⊆ Set.range realFlow :=
    fun v hv => condition_support ∅ (changed x D (sector D v)) M.w hv
  have hw := weight_product (D:=fun _ => ℤ) (w:=fun _ : Bond n => w) (fun _ => h.mass)
  have hu : Summable (F ∘ realFlow) := by
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (M.pos _).le (bit_nn _))
      (fun z => ?_) hw.sum
    simp only [Function.comp_apply,F,M,mobile,price_eq,layer]
    exact mul_le_of_le_one_right (hw.nn z) (bit_le _)
  refine ⟨fun _ => bit_nn _,?_⟩
  exact (realFlow_inj.hasSum_iff (f:=F) (fun v hv => not_ne_iff.mp
    fun hg => hv (hh hg)) |>.mp hu.hasSum).summable

theorem read_sector (h : Good w) (D : Site n → ℝ) (hx : x ≠ 0) (t : ℝ) :
    count (cost h n).w (sector D) (mobile ∅ x D) t = ∑' z, layer w (changed x D t) z := by
  rw [count,slice_mobile hx,massOf,(integral_mass h _).tsum_eq]

theorem free_source (h : Good w) (D : Site n → ℝ) (hx : x ≠ 0) :
    reward (lengthCost x)/2 * (∑' z, layer w D z) ≤
    (∑' z, layer w (changed x D 1) z) + (∑' z, layer w (changed x D (-1)) z) := by
  have ht := pay (Z:=bridgeAt h D hx) (route x).trial (mobile_bound h D) (mobile_free hx ∅ D)
  simp only [score,bridgeAt,read_sector h D hx,changed_zero] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (prize_empty (route x).trial)
    (mul_nonneg (reward_pos (lengthCost x)).le (show 0 ≤ ∑' z, layer w D z from tsum_nonneg (layer_weight h D).nn))]

end Planar

end Phase
end Ohmic
