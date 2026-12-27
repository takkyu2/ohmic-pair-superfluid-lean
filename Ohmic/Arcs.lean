module

public import Ohmic.Sample

/-! Recover the seam charge and the real sign of each resolved jump. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

namespace Sample

variable {V : Type} {M : ℕ}

def atom (e : V × V) : V → ℝ := fun j => jump e j

theorem source {e : V × V} (he : e.1 ≠ e.2) : atom e e.1 = -1 := by
  simp [atom,jump,he.symm]

theorem target {e : V × V} (he : e.1 ≠ e.2) : atom e e.2 = 1 := by
  simp [atom,jump,he]

theorem unique {e e' : V × V} (he : e.1 ≠ e.2) (h : atom e = atom e') : e = e' := by
  have a := source he
  have b := target he
  rw [h] at a b
  apply Prod.ext
  · by_contra hh
    by_cases hh' : e'.2 = e.1 <;> norm_num [atom,jump,Ne.symm hh,hh'] at a
  · by_contra hh
    by_cases hh' : e'.1 = e.2 <;> norm_num [atom,jump,Ne.symm hh,hh'] at b

def decode {T : Type} (dflt : T) (f : V × V → T) (v : V → ℝ) : T :=
  if h : ∃ e : V × V, e.1 ≠ e.2 ∧ atom e = v then f h.choose else dflt

theorem decode_atom {T : Type} (d : T) (f : V × V → T) {e : V × V}
    (he : e.1 ≠ e.2) : decode d f (atom e) = f e := by
  have h : ∃ a : V × V, a.1 ≠ a.2 ∧ atom a = atom e := ⟨e,he,rfl⟩
  rw [decode, dite_eq_left h, unique h.choose_spec.1 h.choose_spec.2]

theorem decode_zero {T : Type} (d : T) (f : V × V → T) :
    decode d f (fun _ => 0) = d := by
  refine dite_eq_right ?_
  rintro ⟨e,he,h⟩
  have := source he
  rw [h] at this
  norm_num at this

/-- Sample at the right endpoint minus the left endpoint. Both evaluations
are left-continuous. Use periodicity at the first left endpoint. -/
def cell (x : Line V M) {n : ℕ} (i : Fin (n+1)) (j : V) : ℝ :=
  occ x j ((i.val+1 : ℝ) / (n+1 : ℝ)) -
  occ x j (if i.val = 0 then 1 else (i.val : ℝ) / (n+1 : ℝ))

def slot (x : Line V M) (n : ℕ) (k : Fin x.1.n) := ⌊(n+1 : ℝ) * time x k⌋₊

theorem slot_lt {x : Line V M} (hx : legal x) (n : ℕ) (k : Fin x.1.n) :
    slot x n k < n+1 := by
  have h := (hx.1 k).1
  unfold slot
  rw [Nat.floor_lt (mul_nonneg (by positivity) h.1.le), Nat.cast_add, Nat.cast_one]
  exact mul_lt_of_lt_one_right (by positivity) h.2

theorem distinct_slots {x : Line V M} (hx : legal x) :
    ∀ᶠ n in atTop, Function.Injective (slot x n) := by
  have he : ∀ k l, time x k < time x l →
      ∀ᶠ n in atTop, slot x n k < slot x n l := by
    intro k l h
    have hd := sub_pos.mpr h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (1 / (time x l - time x k)))] with n hn
    have ha := (div_lt_iff₀ hd).mp hn
    unfold slot
    rw [Nat.floor_lt (mul_nonneg (by positivity) (hx.1 k).1.1.le)]
    have hb := Nat.lt_floor_add_one ((n+1:ℝ) * time x l)
    linarith
  simp only [Function.Injective, eventually_all]
  intro k l
  rcases lt_trichotomy (time x k) (time x l) with h|h|h
  · filter_upwards [he k l h] with n hn using fun heq => (hn.ne heq).elim
  · exact .of_forall fun _ _ => hx.2.1 h
  · filter_upwards [he l k h] with n hn using fun heq => (hn.ne' heq).elim

theorem first_eq_last {x : Line V M} (hx : legal x) (j : V) :
    raw x 0 j = raw x 1 j := by
  rw [hx.2.2.1,raw]
  have ht : ∀ i, ¬time x i < 0 := fun i => (hx.1 i).1.1.not_gt
  simp [ht]

theorem cell_sum {x : Line V M} (hx : legal x) {n : ℕ} (i : Fin (n+1)) :
    cell x i = fun j => ∑ k with slot x n k = i.val, atom (x.1.edge k) j := by
  funext j
  have he : raw x (if i.val = 0 then 1 else (i.val : ℝ)/(n+1 : ℝ)) j =
      raw x ((i.val : ℝ)/(n+1 : ℝ)) j := by
    split
    · rename_i hi
      simpa [hi] using (first_eq_last hx j).symm
    · rfl
  rw [cell, occ_eq_raw hx, occ_eq_raw hx, he]
  simp only [raw, Int.cast_add, Int.cast_sum, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have ht (m : ℕ) : time x k < (m:ℝ)/(n+1:ℝ) ↔ slot x n k < m := by
    rw [slot, Nat.floor_lt (mul_nonneg (by positivity) (hx.1 k).1.1.le),
      lt_div_iff₀ (by positivity : 0 < (n+1:ℝ)), mul_comm]
  have hr := ht (i.val+1)
  rw [Nat.cast_add,Nat.cast_one] at hr
  simp only [hr, ht i.val, atom]
  split_ifs <;> simp
  all_goals exfalso; omega

theorem cell_recognized {x : Line V M} (hx : legal x) {n : ℕ}
    (hs : Function.Injective (slot x n)) (i : Fin (n+1)) (t : V × V → ℝ) (a : V × V → ℤ) :
    decode 0 a (cell x i) = (∑ k with slot x n k = i.val, a (x.1.edge k)) ∧
    decode 1 t (cell x i) = (∏ k with slot x n k = i.val, t (x.1.edge k)) := by
  rw [cell_sum hx]
  by_cases h : ∃ k, slot x n k = i.val
  · obtain ⟨k,hk⟩ := h
    have he : Finset.univ.filter (fun l => slot x n l = i.val) = {k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← hk, hs.eq_iff]
    simp only [he, Finset.sum_singleton, Finset.prod_singleton]
    exact ⟨decode_atom 0 a (hx.1 k).2,decode_atom 1 t (hx.1 k).2⟩
  · push Not at h
    simp [h,decode_zero]

def read {n : ℕ} (t : V × V → ℝ) (a : V × V → ℤ) (b : ℤ → ℝ)
    (A : Fin (n+1) × V → ℝ) : ℝ :=
  b (∑ i, decode 0 a (fun j => A (i,j))) * ∏ i, decode 1 t (fun j => A (i,j))

theorem recover {x : Line V M} (hx : legal x) (t : V × V → ℝ) (a : V × V → ℤ) (b : ℤ → ℝ) :
    ∀ᶠ n : ℕ in atTop, read (n := n) t a b (fun p => cell x p.1 p.2) =
       b (winding a x) * mark t x := by
  filter_upwards [distinct_slots hx] with n hn
  let s : Fin x.1.n → Fin (n+1) := fun k => ⟨slot x n k,slot_lt hx n k⟩
  have eq : ∀ k i, s k = i ↔ slot x n k = i.val := by
    intro k i
    exact Fin.ext_iff
  have ha := Finset.sum_fiberwise Finset.univ s (fun k => a (x.1.edge k))
  have ht := Finset.prod_fiberwise Finset.univ s (fun k => t (x.1.edge k))
  simp only [eq] at ha ht
  unfold read
  simp only [fun i => (cell_recognized hx hn i t a).1,
    fun i => (cell_recognized hx hn i t a).2, ha, ht, winding,mark]

end Sample
end Ohmic
