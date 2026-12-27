module

public import Ohmic.HardSignSwap

/-! A balanced signing with nonpositive interaction, by two-site optimality. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ}

theorem balanced (x : Basis V (equal k)) : ∑ i, spin x i = 0 := by
  simp only [spin,Finset.sum_sub_distrib,count,equal,sub_self]

theorem spin_values (x : Basis V n) (i : V) : spin x i = 0 ∨ spin x i ^ 2 = 1 := by
  simp only [spin,N]
  cases x.val true i <;> cases x.val false i <;> norm_num

def shapes (x : Basis V n) :=
  Finset.univ.filter (fun y : Basis V n => ∀ i, spin y i ^ 2 = spin x i ^ 2)

theorem swap_ok {x y : Basis V n} (hy : y ∈ shapes x) {i j : V}
    (hi : spin y i ≠ 0) (hj : spin y j ≠ 0) : both y i j ∈ shapes x := by
  have he := (Finset.mem_filter.mp hy).2
  have h : spin y j ^ 2 = spin y i ^ 2 :=
    ((spin_values y j).resolve_left hj).trans ((spin_values y i).resolve_left hi).symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l => ?_⟩
  rw [spin_both,← he]
  by_cases hli : l=i
  · subst l; simpa using h
  by_cases hlj : l=j
  · subst l; simpa using h.symm
  rw [Equiv.swap_apply_of_ne_of_ne hli hlj]

theorem anti_order (b F : V → ℝ) (hb : ∑ i, b i = 0)
    (h : ∀ i j, b i ≠ 0 → b j ≠ 0 → (F i-F j)*(b j-b i) ≥ 0) :
    ∑ i, b i * F i ≤ 0 := by
  let s := Finset.univ.filter (fun i => b i ≠ 0)
  have ha (w : V → ℝ) : ∑ i ∈ s, b i*w i = ∑ i, b i*w i := by
    refine Finset.sum_subset (Finset.filter_subset ..) ?_
    intro i _ hi
    have : b i = 0 := by simpa [s] using hi
    simp [this]
  have hs : ∑ i ∈ s, b i = 0 := by
    simpa only [mul_one,hb] using ha (fun _ => 1)
  rw [← ha F]
  by_cases hn : s.Nonempty
  · have hp : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hn
    have hh (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
        b i * F i + b j * F j ≤ b j * F i + b i * F j := by
      linarith only [h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2]
    have ht := Finset.sum_le_sum (s:=s) (fun i hi => Finset.sum_le_sum (s:=s) (hh i hi))
    have ht' (i) : ∑ j ∈ s, (b j*F i+b i*F j) = b i*(∑ j ∈ s, F j) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,zero_mul,zero_add]
    simp only [ht',Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.sum_mul,← Finset.mul_sum,hs,zero_mul] at ht
    exact le_of_mul_le_mul_left (by linarith) hp
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]

theorem sign_choice (hg : Graph J) (x : Basis V (equal k)) :
    ∃ y : Basis V (equal k), (∀ i, spin y i ^ 2 = spin x i ^ 2) ∧
      quadratic J (spin y) ≤ quadratic J (spin x) ∧ quadratic J (spin y) ≤ 0 := by
  have hx : x ∈ shapes x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image (shapes x) (fun y => quadratic J (spin y))
    ⟨x,hx⟩
  refine ⟨y,(Finset.mem_filter.mp hy).2,hm x hx,
    anti_order (spin y) (localField J (spin y)) (balanced y) ?_⟩
  intro i j hi hj
  have h := sub_nonneg.mpr (hm _ (swap_ok hy hi hj))
  rw [swap_energy hg] at h
  linarith only [h,mul_nonneg (graph_nn hg i j) (sq_nonneg (spin y j-spin y i))]

end Ohmic.Fock.Hard
