module

public import Ohmic.SliceBound

/-! At fixed hop count the bounded finite-clock integrals converge to the worldline term. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} [Fintype V] {M k n : ℕ}
variable (D : Data V M)

open Phase.Clock.Dyson (cubeTime)

def sector (m : State V M) := ∑ j, (m j).val

def observable (N : ℕ) (x : Line V M) := Real.cos (phase D x) * single N D.β D.t D.U x

def continuousTerm (m : State V M) (k : ℕ) :=
  rate M D.β D.t ^ k / k.factorial * ∑ l : Fin k → V × V,
    ∫ u, observable D (sector m) (place k ((m,l),u)) ∂cubeTime k

theorem sample_limit {x : Line V M} (h : regular x) :
    Tendsto (fun n => sampled (diagWeight D (n+1) x.1.start) (listAt x (n+1))) atTop
      (𝓝 (observable D (sector x.1.start) x)) := by
  by_cases hx : legal x
  · have hl := (((energy_limit D h).const_mul D.β).neg.rexp.mul_const (hops D x)).mul_const
      (Real.cos (phase D x))
    have hn : number x = sector x.1.start := rfl
    rw [observable,single,ite_eq_left ⟨hx,hn⟩,mul_comm]
    refine hl.congr' ?_
    filter_upwards [sorted_ev h] with n ho
    rw [sampled,ite_eq_left ho.1]
    exact ((eval D h ho).trans (ite_eq_left hx)).symm
  rw [observable,single,ite_eq_right (not_and_of_not_left _ hx),mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [sorted_ev h] with n ho
  rw [sampled,ite_eq_left ho.1]
  exact ((eval D h ho).trans (ite_eq_right hx)).symm

theorem integral_limit (m : State V M) (l : Fin k → V × V) :
    Tendsto (fun n => ∫ u, sampling (diagWeight D (n+1) m) l u ∂cubeTime k) atTop
      (𝓝 (∫ u, observable D (sector m) (place k ((m,l),u)) ∂cubeTime k)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => envelope D)
    (fun _ => (sample_meas ..).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun u => sample_le ..) ?_
  filter_upwards [regular_ae m l] with u hu
  have ht := sample_limit D hu
  have he (n : ℕ) : listAt (place k ((m,l),u)) (n+1) = zip k (l,bins (n+1) u) := by
    unfold listAt
    rw [time_place]
    rfl
  simp only [he] at ht
  exact ht

theorem term_limit (m : State V M) (k : ℕ) :
    Tendsto (fun n => sampledTerm D (n+1) m k) atTop (𝓝 (continuousTerm D m k)) :=
  (tendsto_finsetSum _ (fun l _ => integral_limit D m l)).const_mul _

end Ohmic.Slice
