module

public import Ohmic.SliceFill

/-! Filling with a marked donor and an unsaturated receiver. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Route

open Classical

variable {V : Type} [Fintype V] {M N : ℕ} {i j : V}

theorem fill_bond (h : i ≠ j) (hn : 0 < N) (hv : N < M * Fintype.card V) :
    ∃ m : State V M, (∑ k, (m k).val) = N ∧ 0 < (m i).val ∧ (m j).val < M := by
  have hm : 0 < M := Nat.pos_of_ne_zero fun he => by simp [he] at hv
  let S := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := by simp [h.symm]
  have hc : Fintype.card V = S.card + 2 := by
    have h₁ := Finset.card_erase_add_one (Finset.mem_univ i)
    have h₂ := Finset.card_erase_add_one hj
    rw [Finset.card_univ] at h₁
    unfold S
    omega
  let p := min N M
  let q := min (N-p) (M-1)
  rw [hc,Nat.mul_add,Nat.mul_two] at hv
  have hr : N-p-q ≤ M*S.card := by unfold q p; omega
  obtain ⟨x,hx⟩ := Slice.fill_on S hr
  let m : State V M := fun k =>
    if k = i then ⟨p,by unfold p; omega⟩ else if k = j then ⟨q,by unfold q; omega⟩ else x k
  have hi : (m i).val = p := by simp [m]
  have he : (m j).val = q := by simp [m,h.symm]
  have hs : ∑ k ∈ S, (m k).val = N-p-q := by
    rw [← hx]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ (Finset.univ : Finset V) from
      (by simpa only [S,Finset.mem_erase] using hk)
    simp [m,hkj,hki]
  refine ⟨m,?_,by rw [hi]; unfold p; omega,by rw [he]; unfold q; omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _ hj,hi,he,hs]
  unfold q p
  omega

end Ohmic.Route
