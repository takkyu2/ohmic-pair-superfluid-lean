module

public import Ohmic.MirrorWords

/-! Matrix products for a reflected time half. No entry has a sign restriction. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

variable {X V S : Type} {k n : ℕ}

open scoped Matrix

theorem backwards (f : Fin k → X) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [Fin.rev]
  exact congrArg f (Fin.ext (by simp only; omega))

variable [Fintype S] [DecidableEq S]

abbrev Mat (S : Type) := Matrix S S ℂ

def product (T : X → Mat S) (x : Word X k) : Mat S :=
  (List.ofFn fun i => T (x i)).prod

theorem product_join (T : X → Mat S) (h : ∀ c, (T c).IsHermitian) (x y : Word X k) :
    product T (join x y) = product T x * (product T y)ᴴ := by
  have he : (fun a => (T (y a))ᴴ) = fun a => T (y a) := funext fun a => h (y a)
  unfold product
  rw [List.ofFn_add,List.prod_append,Matrix.conjTranspose_list_prod,List.map_ofFn]
  simp only [join,Fin.append_left',Fin.append_right,Function.comp_def]
  rw [he,backwards]

theorem product_snoc (T : X → Mat S) (x : Word X k) (c : X) :
    product T (Fin.snoc x c) = product T x * T c := by
  rw [product,List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp [product]

theorem sum_join [Fintype X] {R : Type} [AddCommMonoid R] (f : Word X (k+k) → R) :
    ∑ z, f z = ∑ x : Word X k, ∑ y : Word X k, f (join x y) := by
  rw [← halves.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem list_one [Fintype X] {R : Type} [AddCommMonoid R] (f : Word X 1 → R) :
    ∑ z, f z = ∑ c : X, f (fun _ => c) := by
  let e : X ≃ Word X 1 :=
    ⟨fun c _ => c,fun z => z 0,fun _ => rfl,fun z => funext fun i => congrArg z (Subsingleton.elim _ _)⟩
  exact (e.sum_comp f).symm

end Ohmic.Mirror
