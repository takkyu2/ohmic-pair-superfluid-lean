module

public import Ohmic.Conservation

/-!
# Particle–hole conjugation of the second species

The transformation is performed on every clock component including its
occupation state, arcs and holding intervals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical Bath

variable {V : Type}

def complementState (m : State V 1) : State V 1 := fun j => (m j).rev

def hole (x : Line V 1) : Line V 1 :=
  (⟨x.1.n, complementState x.1.start, fun i => (x.1.edge i).swap⟩,x.2)

theorem complement_inv : Function.Involutive (complementState (V := V)) := by
  intro m
  funext j
  exact Fin.rev_rev (m j)

theorem hole_inv : Function.Involutive (hole (V := V)) := by
  rintro ⟨⟨n,m,e⟩,τ⟩
  simp [hole,complement_inv m]

theorem raw_hole (x : Line V 1) (s : ℝ) (j : V) :
    raw (hole x) s j = 1 - raw x s j := by
  have he : ∀ i, jump ((hole x).1.edge i) j = -jump (x.1.edge i) j := by
    intro i
    simp [hole,jump]
    rfl
  have hv : ((hole x).1.start j).val = 1 - (x.1.start j).val := by
    simp only [hole,complementState,Fin.val_rev]
    omega
  have ht : ∀ i, time (hole x) i = time x i := fun _ => rfl
  have hm : (((hole x).1.start j).val : ℤ) = 1 - (x.1.start j).val := by
    have h := (x.1.start j).isLt
    omega
  have negite (p : Prop) [Decidable p] (a : ℤ) :
      (if p then -a else 0) = -(if p then a else 0) := by split <;> simp
  simp only [raw, he, hm, ht, negite,Finset.sum_neg_distrib]
  change 1 - ((x.1.start j).val : ℤ) + -(∑ i, if time x i < s then jump (x.1.edge i) j else 0)
    = 1 - ((x.1.start j).val + ∑ i, if time x i < s then jump (x.1.edge i) j else 0)
  ring

theorem legal_hole {x : Line V 1} (hx : legal x) : legal (hole x) := by
  refine ⟨fun i => ⟨(hx.1 i).1, (hx.1 i).2.symm⟩, hx.2.1, fun j => ?_, fun i j => ?_⟩
  · rw [raw_hole, hx.2.2.1]
    simp only [hole,complementState,Fin.val_rev]
    have h := (x.1.start j).isLt
    omega
  · rw [raw_hole]
    change 1 - raw x (time x i) j ∈ _
    have h := hx.2.2.2 i j
    simp only [mem_Icc] at *
    omega

theorem legal_hole_iff (x : Line V 1) : legal (hole x) ↔ legal x :=
  ⟨fun h => hole_inv x ▸ legal_hole h,legal_hole⟩

theorem occ_hole {x : Line V 1} (hx : legal x) (j : V) (s : ℝ) :
    occ (hole x) j s = 1 - occ x j s := by
  rw [occ_eq_raw (legal_hole hx),occ_eq_raw hx, raw_hole,Int.cast_sub,Int.cast_one]

theorem state_hole {x : Line V 1} (hx : legal x) (s : ℝ) :
    state (hole x) s = complementState (state x s) := by
  funext j
  have h := occ_hole hx j s
  unfold occ at h
  apply Fin.ext
  rw [complementState,Fin.val_rev]
  have he : ((state (hole x) s j).val : ℤ) = 1 - (state x s j).val := by exact_mod_cast h
  omega

theorem winding_hole (x : Line V 1) {a : V × V → ℤ} (ha : ∀ e, a e.swap = -a e) :
    winding a (hole x) = -winding a x := by
  simp only [winding,hole,ha,Finset.sum_neg_distrib]
  rfl

variable [Fintype V]

theorem number_hole (x : Line V 1) :
    number (hole x) + number x = Fintype.card V := by
  unfold number
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : V, 1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hole,complementState,Fin.val_rev]
      have h := (x.1.start j).isLt
      omega
    _ = _ := by simp

theorem single_hole {N : ℕ} (hn : Fintype.card V = 2*N) (β : ℝ)
    {t : V × V → ℝ} (ht : ∀ e, t e.swap = t e)
    {U : State V 1 → ℝ} (hu : ∀ m, (∑ j, (m j).val) = N → U (complementState m) = U m)
    (x : Line V 1) :
    single N β t U (hole x) = single N β t U x := by
  have en := number_hole x
  have eq : number (hole x) = N ↔ number x = N := by omega
  unfold single
  simp only [legal_hole_iff, eq]
  split
  · rename_i h
    have he : ∀ s, U (state (hole x) s) = U (state x s) := by
      intro s
      rw [state_hole h.1]
      apply hu
      have hc := particle_count h.1 s
      rw [h.2] at hc
      unfold occ at hc
      exact_mod_cast hc
    simp only [he,hard_core_boson h.1, hard_core_boson (legal_hole h.1)]
    simp only [hole,ht]
    rfl
  · rfl

theorem hole_meas : Measurable (hole (V := V)) := by
  let p : Word V 1 → Word V 1 := fun w =>
    ⟨w.n, complementState w.start, fun i => (w.edge i).swap⟩
  exact ((measurable_of_countable p).comp measurable_fst).prodMk measurable_snd

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem hole_preserves (r : ℝ) :
    MeasurePreserving hole (paths V 1 r) (paths V 1 r) := by
  let d : ∀ n, Labels V 1 n → Labels V 1 n := fun _ l =>
    (complementState l.1, fun i => (l.2 i).swap)
  have hd : ∀ n, Function.Involutive (d n) := by
    rintro n ⟨x,e⟩
    simp [d,complement_inv x]
  exact path_transform hole_meas d hd (fun _ => id) (fun _ => MeasurePreserving.id _)
    (fun _ => rfl) r

theorem overlap_hole {x y : Line V 1} (hx : legal x) (hy : legal y) :
    overlap x (hole y) = number x - overlap x y := by
  unfold overlap
  have h : (∫ q, occ x q.1 q.2 ∂(Measure.count.prod unitTime)) = (number x : ℝ) := by
    rw [integral_prod_symm _ ((densityBM x).int _)]
    simp only [integral_count,particle_count hx]
    simp
  simp only [occ_hole hy, mul_sub, mul_one]
  rw [integral_sub ((densityBM x).int _) (((densityBM x).mul (densityBM y)).int _), h]

end Ohmic
