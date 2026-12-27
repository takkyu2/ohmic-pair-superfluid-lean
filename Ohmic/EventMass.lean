module

public import Ohmic.ThermalSite

/-! The time integral of the site product is a limit of physical clocks and lies in [0,1]. -/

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

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {B n k : ℕ} [NeZero B] (H : E → Finset V) (A : E → V → ℤ)

def factors (m : Matter) (x : E → Stream B n) :=
  ∏ v, m.d.physical H A m.w m.C v x

def fixed (m : Matter) (l : Listing E k) (u : Fin k → ℝ) :=
  ∏ v, site H A m v l u

def timeMass (m : Matter) (l : Listing E k) :=
  ∫ u, fixed H A m l u ∂cubeTime k

variable {m : Matter}

omit [DecidableEq E] in
theorem sample_bound (hm : m.Proper) (l : Listing E k) (t : Fin k → Stamp B n) :
    sample (factors H A m) l t ∈ Set.Icc 0 1 := by
  have hn : 0 ≤ factors H A m (record l t) :=
    prod_nonneg fun v _ => (physical_bound H A hm v _).1
  exact ⟨mul_nonneg (bit_nn _) hn, (mul_le_of_le_one_left hn (bit_le _)).trans
    ((Finset.prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun v _ => (physical_bound H A hm v (record l t)).1)
      (fun v _ => (physical_bound H A hm v (record l t)).2)).trans_eq (by simp))⟩

omit [DecidableEq E] in
theorem discrete_bound [NeZero n] (hm : m.Proper) (l : Listing E k) :
    discrete (B:=B) (n:=n) (factors H A m) l ∈ Set.Icc 0 1 := by
  rw [discrete,tags_integral]
  exact ⟨mean_lower (fun t => (sample_bound H A hm l t).1),
    avg_upper (fun t => (sample_bound H A hm l t).2)⟩

theorem fixed_converges (hm : m.Proper) (B : ℕ) [NeZero B] (l : Listing E k)
    {u : Fin k → ℝ} (hu : properTimes u) :
    Tendsto (fun n => sample (factors H A m) l (ticks B n u)) atTop
      (𝓝 (fixed H A m l u)) := by
  refine (tendsto_finsetProd univ (fun v _ => site_converges H A hm hu B v l)).congr' ?_
  filter_upwards [hu.sorted B] with n hn
  rw [sample,bit_true (hn.layout l),one_mul]
  rfl

theorem time_converges (hm : m.Proper) (B : ℕ) [NeZero B] (l : Listing E k) :
    Tendsto (fun n => discrete (B:=B) (n:=n+1) (factors H A m) l) atTop
      (𝓝 (timeMass H A m l)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((measurable_of_countable (sample (factors H A m) l)).comp
      (tags_meas B (n+1) k)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (fun u => ?_)) ((times_ae k).mono fun _ => fixed_converges H A hm B l)
  have h := sample_bound H A hm l (tags B (n+1) u)
  exact (Real.norm_of_nonneg h.1).trans_le h.2

theorem time_bound (hm : m.Proper) (l : Listing E k) :
    timeMass H A m l ∈ Set.Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (time_converges H A hm 1 l)
    (.of_forall fun _ => discrete_bound H A hm l)

end Clock.Dyson

end Phase
end Ohmic
