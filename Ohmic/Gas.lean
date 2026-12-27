module

public import Ohmic.EventMass

/-! A summable label law on every finite graph, with unbounded event count. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory

abbrev Events (E : Type) := Σ k, Listing E k

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {B n k : ℕ} [NeZero B] (H : E → Finset V) (A : E → V → ℤ) {m : Matter}

def j (a : Events E) := current a.2

def intensity (m : Matter) := m.J * strong m.b

def intensityAt (m : Matter) (n : ℕ) := jump m.b n m.J * ↑(bins m.b*n)

theorem intensity_pos (hm : m.Proper) : 0 < intensity m :=
  mul_pos hm.jump (strong_pos m.blocks)

theorem intensity_eq (m : Matter) (n : ℕ) :
    intensityAt m n = intensity m * (1 - 1/((n:ℝ)+1)) := by
  have hb := bins_pos m.blocks
  rw [intensityAt,Nat.cast_mul,jump,rate,cell,intensity]
  field_simp
  ring

theorem intensity_bound (hm : m.Proper) (n : ℕ) :
    intensityAt m n ∈ Set.Icc 0 (intensity m) := by
  rw [intensity_eq]
  have hj := intensity_pos hm
  refine ⟨mul_nonneg hj.le (sub_nonneg.mpr ?_),mul_le_of_le_one_right hj.le
    (sub_le_self _ (by positivity))⟩
  exact (div_le_one (by positivity)).mpr (by simp)

theorem intensity_converges (m : Matter) :
    Tendsto (intensityAt m) atTop (𝓝 (intensity m)) := by
  simp only [funext (intensity_eq m)]
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub 1).const_mul
    (intensity m)

def p (m : Matter) (a : Events E) :=
  intensity m ^ a.1 / a.1.factorial * timeMass H A m a.2

def pAt (m : Matter) (n : ℕ) [NeZero n] (a : Events E) :=
  intensityAt m n ^ a.1 / a.1.factorial *
    discrete (B:=bins m.b) (n:=n) (factors H A m) a.2

def major (J : ℝ) (a : Events E) := J^a.1 / a.1.factorial

omit [DecidableEq E] in
theorem major_sum {J : ℝ} (hJ : 0 ≤ J) : Summable (major (E:=E) J) := by
  rw [summable_sigma_of_nonneg (f:=major (E:=E) J) (fun a => by unfold major; positivity)]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  refine (Real.summable_pow_div_factorial (↑(Fintype.card (E × Mark)) * J)).congr (fun k => ?_)
  simp only [major,Listing,tsum_fintype,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,mul_pow,mul_div_assoc]

theorem p_bound (hm : m.Proper) (a : Events E) :
    p H A m a ∈ Set.Icc 0 (major (intensity m) a) := by
  have := intensity_pos hm
  exact ⟨mul_nonneg (by positivity) (time_bound H A hm _).1,
    mul_le_of_le_one_right (by positivity) (time_bound H A hm _).2⟩

omit [DecidableEq E] in
theorem pAt_bound [NeZero n] (hm : m.Proper) (a : Events E) :
    pAt H A m n a ∈ Set.Icc 0 (major (intensity m) a) := by
  have h := intensity_bound hm n
  have := h.1
  exact ⟨mul_nonneg (by positivity) (discrete_bound H A hm _).1,
    (mul_le_of_le_one_right (by positivity) (discrete_bound H A hm _).2).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 _) (by positivity))⟩

theorem p_converges (hm : m.Proper) (a : Events E) :
    Tendsto (fun n => pAt H A m (n+1) a) atTop (𝓝 (p H A m a)) :=
  ((((intensity_converges m).comp (tendsto_add_atTop_nat 1)).pow _).div_const _).mul
    (time_converges H A hm _ _)

theorem p_weight (hm : m.Proper) : Weight (p H A m) :=
  ⟨fun a => (p_bound H A hm a).1,
    .of_nonneg_of_le (fun a => (p_bound H A hm a).1) (fun a => (p_bound H A hm a).2)
      (major_sum (intensity_pos hm).le)⟩

end Clock.Dyson

end Phase
end Ohmic
