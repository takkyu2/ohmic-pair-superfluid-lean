module

public import Ohmic.Filling

/-! No loss or duplication of Fock basis paths and a joint lower window. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

namespace Well

variable {B n : ℕ} [NeZero B] {d : Well} {g N : Numbers B n}

/-- All admissible occupations whose changes are given by g occur exactly once. -/
theorem covers (h : d.admitted N)
    (hd : ∀ s a z, N s a - N s z = g s a - g s z) :
    ∃! m, m ∈ space (d.ν+1) ∧ d.number g m = N := by
  have hf (s : Bool) : ∃ m : ℕ, m < d.ν+1 ∧ ∀ a, (d.ν:ℤ) - holes (g s) m a = N s a := by
    obtain ⟨z,hz⟩ := reaches (g s)
    have ha := h s z
    refine ⟨((d.ν:ℤ) - N s z).toNat,by omega,fun a => ?_⟩
    rw [holes,← hz,Int.toNat_of_nonneg (by omega)]
    linarith only [hd s a z]
  obtain ⟨i,hi,he⟩ := hf true
  obtain ⟨j,hj,hf'⟩ := hf false
  have hn : d.number g (i,j) = N := by
    funext s a
    cases s
    · exact hf' a
    exact he a
  refine ⟨(i,j),⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,hn⟩,?_⟩
  intro m hm
  have heq (s) : baseHole m s = baseHole (i,j) s := by
    have ht := congrFun (congrFun (hm.2.trans hn.symm) s) (startCell B n)
    simp only [number,holes] at ht
    omega
  exact Prod.ext (heq true) (heq false)

def bounded (g : Numbers B n) (D : ℕ) :=
  ∀ s m a, holes (g s) m a ≤ ↑(m+D)

theorem allowed_window {H D : ℕ} {m : Minima} {v : ℝ}
    (hg : bounded g D) (hm : m ∈ space H) (hb : (H:ℝ) + D + v^2*d.ν ≤ d.ν) :
    d.admitted (d.number g m) ∧ d.innerBand (d.number g m) v := by
  have hl (s a) : v^2 * (d.ν:ℝ) ≤ (d.number g m s a:ℝ) := by
    have h₁ : (baseHole m s:ℝ) ≤ H := by exact_mod_cast (base_bound hm s).le
    have h₂ : (holes (g s) (baseHole m s) a:ℝ) ≤ (baseHole m s:ℝ)+D := by
      exact_mod_cast hg s (baseHole m s) a
    rw [number,Int.cast_sub,Int.cast_natCast]
    linarith
  refine ⟨fun s a => ⟨?_,(d.number_top g m s a).trans (sub_le_self _ (by positivity))⟩,hl⟩
  exact_mod_cast (show 0 ≤ (d.number g m s a:ℝ) from le_trans (by positivity) (hl s a))

end Well

end Clock

end Phase
end Ohmic
