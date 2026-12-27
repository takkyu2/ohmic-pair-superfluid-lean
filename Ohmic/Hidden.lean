module

public import Ohmic.Shuffle
public import Ohmic.Discrepancy

/-! Uniform bin shadows and a fair reversal flag. These auxiliary variables will be summed out. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {b B n : ℕ}

abbrev Hidden (b n : ℕ) := Bool × Order (bins b) × Tape b n

def post (σ : Order B) : Equiv.Perm (Order B) where
  toFun τ := τ.trans σ
  invFun τ := τ.trans σ.symm
  left_inv := fun τ => Equiv.ext fun i => σ.symm_apply_apply (τ i)
  right_inv := fun τ => Equiv.ext fun i => σ.apply_symm_apply (τ i)

def beforeOrder (σ : Order B) : Equiv.Perm (Order B) where
  toFun τ := σ.trans τ
  invFun τ := σ.symm.trans τ
  left_inv := fun τ => Equiv.ext fun i => congrArg τ (σ.apply_symm_apply i)
  right_inv := fun τ => Equiv.ext fun i => congrArg τ (σ.symm_apply_apply i)

def flipOrder (τ : Order B) := τ.trans (reflect B)

theorem flipOrder_twice (τ : Order B) : flipOrder (flipOrder τ) = τ :=
  Equiv.ext fun _ => Fin.rev_rev _

def undo (z : Hidden b n) : Hidden b n := (!z.1,flipOrder z.2.1,z.2.2)

theorem undo_twice (z : Hidden b n) : undo (undo z) = z := by simp [undo,flipOrder_twice]

def backwards (b n : ℕ) : Equiv.Perm (Hidden b n) := ⟨undo,undo,undo_twice,undo_twice⟩

def rotating {B : ℕ} (S : Finset (Fin B)) (τ : Order B) := S.map τ.toEmbedding

theorem mem_rotating (S : Finset (Fin B)) (τ : Order B) (i) :
    i ∈ rotating S τ ↔ τ.symm i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    simpa using hj
  exact fun h => mem_map.mpr ⟨τ.symm i,h,τ.apply_symm_apply i⟩

theorem rev_rotating (S : Finset (Fin B)) (τ : Order B) (i : Fin B) :
    i ∈ rotating S (flipOrder τ) ↔ i.rev ∈ rotating S τ := by
  rw [mem_rotating,mem_rotating]
  rfl

theorem disjoint_rev (S : Finset (Fin B)) (τ ρ : Order B) :
    Disjoint (rotating S (flipOrder τ)) (rotating S (flipOrder ρ)) ↔
      Disjoint (rotating S τ) (rotating S ρ) := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h i hi hj
    exact h (a:=i.rev) (by simpa only [rev_rotating,Fin.rev_rev] using hi)
      (by simpa only [rev_rotating,Fin.rev_rev] using hj)
  exact fun h _ hi hj => h ((rev_rotating ..).mp hi) ((rev_rotating ..).mp hj)

def uniform (B : ℕ) : ℝ := ((Fintype.card (Order B):ℝ) * 2)⁻¹

theorem uniform_pos (B : ℕ) : 0 < uniform B := by unfold uniform; positivity

def liftRaw (b : ℕ) (J : ℝ) (z : Hidden b n) := uniform (bins b) * bare b J z.2.2

theorem liftRaw_nn {J : ℝ} (hj : 0 ≤ J) (z : Hidden b n) : 0 ≤ liftRaw b J z :=
  mul_nonneg (uniform_pos _).le (bare_nn _ hj _)

namespace Recipe

variable (p : Recipe) (S : Finset (Fin (bins b)))

def reveal (z : Hidden b n) : Tape b n :=
  if z.1 then back (p.arrange S (flipOrder z.2.1) z.2.2) else p.arrange S z.2.1 z.2.2

def machine (n : ℕ) (J η θ : ℝ) : Device (Hidden b n) b n where
  read := p.reveal S
  p := liftRaw b J
  g z := p.amplitude b z.2.2
  binsAt z := rotating S z.2.1
  η := η
  θ := θ

theorem reveal_undo (z : Hidden b n) : p.reveal S (backwards b n z) = back (p.reveal S z) := by
  rcases z with ⟨_|_,τ,y⟩ <;> simp [reveal,backwards,undo,flipOrder_twice,back_twice]

theorem reveal_visits (z : Hidden b n) : visits (p.reveal S z) = visits z.2.2 := by
  unfold reveal
  split <;> simp only [reverse_visits,p.arrange_visits]

theorem reveal_flux (z : Hidden b n) (s) : flux s (p.reveal S z) =
    if z.1 then -flux s z.2.2 else flux s z.2.2 := by
  unfold reveal
  split <;> simp only [reverse_flux,p.arrange_flux]

theorem reveal_balanced {z : Hidden b n} (h : p.accepts z.2.2) :
    netDiff (p.reveal S z) = 0 := by
  have he := sub_eq_zero.mp h.balanced
  simp [netDiff,p.reveal_flux,he]

theorem reveal_energy {z : Hidden b n} (h : p.accepts z.2.2) :
    energy (p.reveal S z) = energy z.2.2 := by
  have he (τ) : netDiff (p.arrange S τ z.2.2) = 0 := by
    simp only [netDiff,p.arrange_flux]; exact h.balanced
  unfold reveal
  split <;> simp only [back_energy (he _),p.arrange_energy]

theorem reveal_close {z : Hidden b n} (h : p.accepts z.2.2) :
    shadowing (p.reveal S z) (2*p.K+1) := by
  have he (τ) : shadowing (p.arrange S τ z.2.2) (2*p.K+1) := by
    by_cases hy : p.cheap z.2.2
    · exact few_shadow ((p.arrange_visits S τ z.2.2).trans_le hy.2.1)
    simpa only [arrange,roll,ite_eq_right hy] using h.close
  unfold reveal
  split
  · exact back_shadow (he _)
  exact he _

theorem reveal_paired {z : Hidden b n} (h : p.cheap z.2.2) : paired (p.reveal S z) := by
  have he (τ) := ((p.arrange_cheap S τ _).mpr h).1
  unfold reveal
  split
  · exact reverse_pair _ (he _)
  exact he _

theorem reveal_mem (hS : S.card = p.K) {z : Hidden b n} (h : p.cheap z.2.2) :
    used (p.reveal S z) ⊆ rotating S z.2.1 := by
  unfold reveal
  split
  · intro i hi
    have hi' : i.rev ∈ used (p.arrange S (flipOrder z.2.1) z.2.2) := by
      simpa [used,reverse_marks] using hi
    have hh := (rev_rotating S z.2.1 i.rev).mp (p.arrange_mem hS _ h hi')
    simpa only [Fin.rev_rev] using hh
  exact p.arrange_mem hS _ h

end Recipe

end Clock

end Phase
end Ohmic
