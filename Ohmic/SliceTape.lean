module

public import Ohmic.SlicePower
public import Ohmic.Rate

/-! Almost sure preservation of chronological order, occupations and the closing constraint. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Slice

open Classical
open Finset

variable {V : Type} {M k n : ℕ}

open Phase.Clock.Dyson (tag_rank properTimes ticks cubeTime times_ae)

def regular (x : Line V M) :=
  (∀ i, time x i ∈ Set.Ioo 0 1) ∧ Function.Injective (time x)

def listAt (x : Line V M) (n : ℕ) [NeZero n] :=
  zip x.1.n (x.1.edge,bins n (time x))

def tape (x : Line V M) (n : ℕ) [NeZero n] := assign (listAt x n)

def ordered (x : Line V M) (n : ℕ) [NeZero n] :=
  distinct (listAt x n) ∧ ∀ i j,
    (bin n (time x i)).val < (bin n (time x j)).val ↔ time x i < time x j

variable {x : Line V M}

theorem sorted_ev (h : regular x) : ∀ᶠ n in atTop, ordered x (n+1) := by
  have hp : properTimes (time x) := ⟨fun i => Set.Ioo_subset_Ico_self (h.1 i),h.2⟩
  filter_upwards [hp.sorted 1] with n hn
  refine ⟨fun i j hij => hn.1 ((stamp (n+1)).injective hij),fun i j => ?_⟩
  rw [bin_eq,bin_eq]
  exact hn.2 i j

theorem time_place (m : State V M) (l : Fin k → V × V) (u : Fin k → ℝ) :
    time (place k ((m,l),u)) = u := by
  change (fun i : Fin k => if h : i.val < k then u ⟨i.val,h⟩ else 0) = u
  funext i
  rw [dite_eq_left i.isLt]

theorem regular_ae (m : State V M) (l : Fin k → V × V) :
    ∀ᵐ u ∂cubeTime k, regular (place k ((m,l),u)) := by
  have ht (i : Fin k) : ∀ᵐ u ∂cubeTime k, u i ∈ Set.Ioo (0:ℝ) 1 :=
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin k => unitTime) (i:=i)).eventually
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [times_ae k,ae_all_iff.mpr ht] with u hu hx
  unfold regular
  rw [time_place]
  exact ⟨hx,hu.2⟩

variable [NeZero n]

theorem stock_at (ho : ordered x n) (i : ℕ) (s : ℝ)
    (hs : ∀ j, (bin n (time x j)).val < i ↔ time x j < s) :
    stock x.1.start (tape x n) i = raw x s := by
  rw [stock,tape,sum_assign ho.1 (fun j b => if j.val < i then change b else 0)
    (fun _ => by simp [change])]
  funext z
  simp only [Pi.add_apply,unpack,Finset.sum_apply,raw]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change (if (bin n (time x j)).val < i then jump (x.1.edge j) else 0) z = _
  simp only [hs]
  split <;> rfl

theorem stock_bin (h : regular x) (ho : ordered x n) (i : ℕ) :
    stock x.1.start (tape x n) i = raw x (i/n) := by
  refine stock_at ho i _ fun j => ?_
  have hp := (h.1 j).1
  rw [bin_eq,tag_rank (Set.Ioo_subset_Ico_self (h.1 j)),one_mul,Nat.floor_lt (by positivity),
    lt_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]

theorem stock_close (h : regular x) (ho : ordered x n) :
    stock x.1.start (tape x n) n = raw x 1 := by
  rw [stock_bin h ho,div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem stock_jump (ho : ordered x n) (j : Fin x.1.n) :
    stock x.1.start (tape x n) (bin n (time x j)).val = raw x (time x j) :=
  stock_at ho _ _ fun i => ho.2 i j

end Ohmic.Slice
