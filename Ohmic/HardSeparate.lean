module

public import Ohmic.HardDilute

/-! Two disjoint independent sets for all balanced sectors up to half filling. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}
variable {L k : ℕ} {p t u ε δ w d : ℝ}

def colored (he : Even L) (i : Square L) : Bool := decide (shade he i = 0)

theorem colored_step (he : Even L) {d : Square L} (hd : d ∈ steps L) (i : Square L) :
    colored he (i+d) ≠ colored he i := by
  have hh : ∀ a b : ZMod 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
  exact hh _ _ (shade_step he hd i)

variable [NeZero L]

def side (he : Even L) (s : Bool) := Finset.univ.filter (fun i => colored he i = s)

theorem side_card (he : Even L) (s : Bool) : 2*(side he s).card = L^2 := by
  let d : Square L := (1,0)
  have hd : d ∈ steps L := by simp [steps,d]
  let f (b : Bool) (i : Square L) : ℕ := if colored he i = b then 1 else 0
  have hh (b : Bool) : ∑ i, f b i = (side he b).card := by simp [f,side]
  have hs : ∑ i, f s i = ∑ i, f (!s) i := by
    rw [← Equiv.sum_comp (Equiv.addRight d) (f s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if colored he (i+d) = s then (1:ℕ) else 0) = _
    have hn := colored_step he hd i
    unfold f
    generalize colored he i = a at *
    generalize colored he (i+d) = b at *
    cases a <;> cases b <;> cases s <;> simp_all
  have hf (i : Square L) : f s i + f (!s) i = 1 := by
    unfold f; cases colored he i <;> cases s <;> simp
  rw [← hh,two_mul,hs]
  conv_lhs => lhs; rw [← hs]
  rw [← Finset.sum_add_distrib]
  simp [hf,Square,ZMod.card,sq]

theorem separated_bits (he : Even L) (hk : 2*k ≤ L^2) :
    ∃ x : Basis (Square L) (equal k), ∀ s i, x.val s i = true → colored he i = s := by
  have hh (s) : k ≤ (side he s).card := by have := side_card he s; omega
  choose A hA hc using fun s => Finset.exists_subset_card_eq (hh s)
  let x := fun s i => decide (i ∈ A s)
  have hx : totals x = equal k := by
    funext s
    have heq (i) : (x s i).toNat = if i ∈ A s then 1 else 0 := by
      by_cases h : i ∈ A s <;> simp [x,h]
    simp [totals,heq,equal,hc]
  refine ⟨⟨x,hx⟩,fun s i h => ?_⟩
  exact (Finset.mem_filter.mp (hA s (of_decide_eq_true h))).2

theorem color_empty (he : Even L) {x : Basis (Square L) (equal k)}
    (hx : ∀ s i, x.val s i = true → colored he i = s) (s : Bool) (i : Square L) (hi : x.val s i = true) :
    x.val (!s) i = false := by
  by_contra! h
  have e := (hx s i hi).symm.trans (hx (!s) i (by simpa using h))
  cases s <;> simp at e

theorem color_step_empty (he : Even L) {x : Basis (Square L) (equal k)}
    (hx : ∀ s i, x.val s i = true → colored he i = s)
    (s : Bool) (i j : Square L) (hi : x.val s i = true) (h : square L i j ≠ 0) :
    x.val s j = false := by
  have hd : j-i ∈ steps L := by by_contra hn; simp [square,hn] at h
  have hn := colored_step he hd i
  rw [add_sub_cancel] at hn
  by_contra! hh
  exact hn ((hx s j (by simpa using hh)).trans (hx s i hi).symm)

theorem color_zero (he : Even L) {x : Basis (Square L) (equal k)}
    (hx : ∀ s i, x.val s i = true → colored he i = s) : pairs x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x.val true i = true
  · have hh : x.val false i = false := color_empty he hx true i hi
    simp [N,hh]
  simp [N,hi]

theorem color_single (he : Even L) {x : Basis (Square L) (equal k)}
    (hx : ∀ s i, x.val s i = true → colored he i = s)
    (s : Bool) (i j : Square L) :
    factor (square L) x s i j * second x s i j (point x) = square L i j * N x s i := by
  by_cases hj : square L i j = 0
  · simp [factor,hj]
  by_cases hi : x.val s i = true
  · have h := color_step_empty he hx s i j hi hj
    simp [factor,second,live,hi,h,color_empty he hx s i hi,point,N]
  simp [factor,live,hi,N]

theorem color_hop (he : Even L) (hL : 3 ≤ L) {x : Basis (Square L) (equal k)}
    (hx : ∀ s i, x.val s i = true → colored he i = s) :
    (model (square L) (equal k)).scalarHop (point x) = 8*k := by
  have h := square_regular hL
  rw [form_expansion ⟨h.bin,h.sym,h.diag⟩]
  have hh (f : Basis (Square L) (equal k) → ℝ) : ∑ y, point x y * f y = f x := by
    simp [point,ite_mul]
  rw [hh]
  simp only [color_single he hx,← Finset.sum_mul,h.row,← Finset.mul_sum,count,equal,
    Fintype.sum_bool]
  ring

end Ohmic.Fock.Hard
