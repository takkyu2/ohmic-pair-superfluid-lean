module

public import Ohmic.RouteOrder
public import Ohmic.RouteFill

/-! Every nonzero symmetric bond supports a moving loop at all interior fillings. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Route

open Classical

variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {M N : ℕ} {β : ℝ} {t : V × V → ℝ}

theorem bounce (hβ : 0 < β) (U : State V M → ℝ) (hn : 0 < N)
    (hv : N < M * Fintype.card V) {i j : V} (h : i ≠ j)
    (ht : t (i,j) ≠ 0) (hr : t (j,i) ≠ 0) : moving N β t U := by
  obtain ⟨m,hm,hi,hj⟩ := fill_bond h hn hv
  let e (k : Fin 2) : V × V := if k = 0 then (i,j) else (j,i)
  refine (move_iff hβ U).2 ⟨2,m,e,⟨hm,?_,?_,?_⟩, by decide⟩
  · intro k
    fin_cases k <;> simp [e,h,h.symm,ht,hr]
  · intro k
    rw [Fin.sum_univ_two]
    simp [e,jump]
  intro k l
  have hl := (m l).isLt
  fin_cases k
  · simp; omega
  · simp [e,jump]
    split_ifs with a b
    · exact (h (b.trans a.symm)).elim
    · subst l; omega
    · subst l; omega
    · omega

omit [MeasurableSingletonClass V] in
theorem necessary (hβ : 0 < β) {U : State V M → ℝ} (h : moving N β t U) :
    0 < N ∧ N < M * Fintype.card V ∧ ∃ i j, i ≠ j ∧ t (i,j) ≠ 0 := by
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero h.ne'
  obtain ⟨hl,hn,ht⟩ := (supported hβ U x).mp hx.1
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (time x)
    ⟨⟨0,Nat.pos_of_ne_zero hx.2⟩,Finset.mem_univ _⟩
  have he (j : V) : raw x (time x i) j = (x.1.start j).val := by
    simp [raw,fun k => not_lt.mpr (hi k (Finset.mem_univ _))]
  obtain ⟨s,hs⟩ := post hl i
  let a := (x.1.edge i).1
  let b := (x.1.edge i).2
  have hab : a ≠ b := (hl.1 i).2
  have h1 := (raw_bounds hl s a).1
  have h2 := (raw_bounds hl s b).2
  rw [hs,he,jump,ite_eq_right hab.symm,ite_eq_left rfl] at h1
  rw [hs,he,jump,ite_eq_left rfl,ite_eq_right hab] at h2
  rw [← hn,number]
  refine ⟨lt_of_lt_of_le (show 0 < (x.1.start a).val by omega)
    (Finset.single_le_sum (f := fun k => (x.1.start k).val) (by intros; omega) (Finset.mem_univ a)),
    ?_,a,b,hab,ht i⟩
  calc
    _ < ∑ _j : V, M := Finset.sum_lt_sum (fun j _ => Nat.le_of_lt_succ (x.1.start j).isLt)
      ⟨b,Finset.mem_univ _,by omega⟩
    _ = _ := by simp [Nat.mul_comm]

theorem symmetric_iff (hβ : 0 < β) (U : State V M → ℝ) (ht : ∀ e, t e.swap = t e) :
    moving N β t U ↔ 0 < N ∧ N < M * Fintype.card V ∧ ∃ i j, i ≠ j ∧ t (i,j) ≠ 0 := by
  refine ⟨necessary hβ, ?_⟩
  rintro ⟨hn,hv,i,j,h,g⟩
  exact bounce hβ U hn hv h g ((ht (i,j)).trans_ne g)

end Ohmic.Route
