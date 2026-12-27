module

public import Ohmic.Thermostat

/-! On a regular star, every occupied interior edge carries exactly a neutral doublet. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Tensor

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {B n : ℕ} {H : E → Finset V} {A : E → V → ℤ}

def marks (x : Word Slot n) := ∑ i, deg (x i)

def neutral (x : Word Slot n) := total (markCharge diff) x = 0

def simple (x : Word Slot n) := marks x ≤ 2 ∧ neutral x

def paired (x : Stream B n) := ∀ b, simple (x b)

def used (x : Stream B n) := univ.filter fun b => 0 < marks (x b)

theorem marks_nil {x : Word Slot n} : marks x = 0 ↔ ∀ i, x i = none := by
  simp [marks,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),deg]

theorem nil_total {x : Word Slot n} (hx : marks x = 0) (d : Mark → ℤ) :
    total (markCharge d) x = 0 := by simp [total,marks_nil.mp hx,markCharge]

theorem nil_prefix {x : Word Slot n} (hx : marks x = 0) (d : Mark → ℤ) (k : ℕ) :
    pre (markCharge d) x k = 0 := by simp [pre,marks_nil.mp hx,markCharge]

theorem mark_one {x : Word Slot n} (hx : marks x = 1) : ¬neutral x :=
  charge_one (E:=Fin n) (x:=x) hx (d:=fun _ => diff) (fun _ => diff_ne)

theorem simple.two {x : Word Slot n} (h : simple x) (hx : 0 < marks x) : marks x = 2 := by
  have := h.1
  have : marks x ≠ 1 := fun he => mark_one he h.2
  omega

theorem paired.signal {x : Stream B n} (h : paired x) (a : Time B n) :
    Clock.signal x a = pre (markCharge diff) (x a.1) a.2.val := by
  have he (b) : total (markCharge diff) (x b) = 0 := (h b).2
  simp [Clock.signal,cursor,he]

theorem used_signal {x : Stream B n} (h : paired x) {a : Time B n} (ha : a.1 ∉ used x) :
    signal x a = 0 := by
  simp [used] at ha
  rw [h.signal,nil_prefix ha]

theorem card_used (x : Stream B n) : (used x).card ≤ visits x := by
  have hh := sum_le_sum (s:=used x) (f:=fun _ => 1) (g:=fun i => marks (x i))
    fun i hi => (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul,mul_one] at hh
  exact hh.trans (sum_le_sum_of_subset (subset_univ _))

omit [DecidableEq E] in
theorem number_pack (x : E → Stream B n) (b : Fin B) :
    number (pack x b) = ∑ e, marks (x e b) := by
  simp only [number,size,marks]
  rw [sum_comm]
  rfl

omit [DecidableEq E] in
theorem count_pack (x : E → Stream B n) : count (pack x) = ∑ e, visits (x e) := by
  simp only [count,number_pack,marks,visits]
  rw [sum_comm]

theorem unique_other {f : E → ℕ} {e i j : E} (h : ∑ a, f a ≤ 2)
    (he : 0 < f e) (hi : 0 < f i) (hj : 0 < f j) (h₁ : i ≠ e) (h₂ : j ≠ e) : i = j := by
  by_contra hne
  have h₃ : f e + (f i + f j) ≤ ∑ a, f a := by
    rw [← add_sum_erase _ _ (mem_univ e),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨h₁,mem_univ i⟩)]
    exact Nat.add_le_add_left (Nat.add_le_add_left (single_le_sum
      (f:=f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr
        ⟨Ne.symm hne,mem_erase.mpr ⟨h₂,mem_univ j⟩⟩)) (f i)) (f e)
  omega

omit [DecidableEq E] in
theorem another (ha : Linked H A) {j : E → ℤ} {v : V} (h : ∑ i, j i * A i v = 0)
    {e : E} (he : j e ≠ 0) (hv : v ∈ H e) :
    ∃ f, f ≠ e ∧ j f ≠ 0 ∧ v ∈ H f := by
  by_contra hn
  apply mul_ne_zero he ((ha _ _).mpr hv)
  rw [← h,Finset.sum_eq_single e]
  · intro i _ hi
    by_cases hh : j i = 0
    · rw [hh,zero_mul]
    have hh' : A i v = 0 := not_ne_iff.mp fun hc => hn ⟨i,hi,hh,(ha _ _).mp hc⟩
    rw [hh',mul_zero]
  simp

theorem isolated (ha : Linked H A) (hc : ∀ e, (H e).card = 2) (hi : Function.Injective H)
    (u : Finset V) (x : touching H u → Stream B n) (b : Fin B)
    (hs : ¬irregular (inc (inner H A u)) (pack x b))
    (e : touching H u) (he : H e ⊆ u) : simple (x e b) := by
  let j := fun i => total (markCharge diff) (x i b)
  have hh : ∑ i, marks (x i b) ≤ 2 := by
    rw [← number_pack]
    have := mt Or.inl hs
    omega
  have h0 := not_ne_iff.mp (mt Or.inr hs)
  have hp (i) (h : j i ≠ 0) : 0 < marks (x i b) :=
    Nat.pos_of_ne_zero fun hn => h (nil_total hn _)
  refine ⟨(single_le_sum (f:=fun i => marks (x i b))
    (fun _ _ => Nat.zero_le _) (mem_univ e)).trans hh,?_⟩
  change j e = 0
  by_contra hne
  have h₁ (v : V) (hv : v ∈ H e) : ∃ i : touching H u, i ≠ e ∧ j i ≠ 0 ∧ v ∈ H i := by
    have h₂ := congrFun h0 (⟨v,he hv⟩ : u)
    rw [total_pack] at h₂
    exact another (H:=fun i : touching H u => H i) (A:=fun i w => A i w)
      (fun i w => ha i w) (j:=j) h₂ hne hv
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [hc]; decide : 0 < (H e).card)
  obtain ⟨i,hi',hi'',_⟩ := h₁ v hv
  have sub : H e ⊆ H i := by
    intro z hz
    obtain ⟨k,hk,hk',hk''⟩ := h₁ z hz
    rw [unique_other hh (hp e hne) (hp i hi'') (hp k hk') hi' hk]
    exact hk''
  exact hi' (Subtype.ext (hi (eq_of_subset_of_card_le sub (by rw [hc,hc])).symm))

end Clock

end Phase
end Ohmic
