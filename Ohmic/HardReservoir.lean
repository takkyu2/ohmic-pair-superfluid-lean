module

public import Ohmic.HardSectors

/-! Exact sector formula for the continuum variational edge with no restriction on bath entanglement. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V]
    {S : Set V} {k : Counts} {p t U : ℝ}

abbrev Full (V : Type) [Fintype V] [MeasurableSpace V] (n : Bool → ℕ) (p : ℝ) :=
  Atom V (Basis V n) p

abbrev Slice (S : Set V) (n : Bool → ℕ) (k : Counts) (p : ℝ) :=
  {x : Full V n p // mark S x.1 = k}

def base (x : Slice S n k p) : Fiber S n k := ⟨x.val.1,x.property⟩

def pieces (S : Set V) (x : Slice S n k p) :
    Full S k.1 p × Full (Sᶜ : Set V) k.2 p :=
  ((left S (base x), part S x.val.2),(right S (base x), part Sᶜ x.val.2))

theorem pieces_surj (S : Set V) (p : ℝ) (hk : k ∈ marks S n) :
    Function.Surjective (pieces (n:=n) (k:=k) (p:=p) S) := by
  rintro ⟨⟨a,f⟩,⟨b,g⟩⟩
  obtain ⟨x,hx⟩ := joined S k hk (a,b)
  obtain ⟨ha,hb⟩ := Prod.mk.inj hx
  refine ⟨⟨(x.val,sew S f g),x.property⟩,?_⟩
  exact Prod.ext (Prod.ext ha (part_sew S f g)) (Prod.ext hb (other_sew S f g))

omit [MeasurableSingletonClass V] in
theorem norm_eq (x y : Full V n p) : normK x y = point x.1 y.1 * innerK x.2 y.2 := by
  simp [point,normK,ite_mul]

theorem form_eq (J : V → V → ℝ) (t U : ℝ) (x y : Full V n p) :
    (model J n).microK p t U x y =
      point x.1 y.1 * (energyK (charge (spin x.1)) x.2 y.2 +
        U*pairs x.1*innerK x.2 y.2) - t*hopping J x.1 y.1*innerK x.2 y.2 := by
  simp [point,microK,model,ite_mul]

theorem norm_cut (hp : 0 ≤ p) (x y : Slice S n k p) :
    normK x.val y.val = times normK normK (pieces S x) (pieces S y) := by
  simp only [norm_eq,times,pieces]
  rw [show point x.val.1 y.val.1 = _ from point_cut (base x) (base y),
    split_inner S hp]
  ring!

theorem form_cut (hp : 0 ≤ p) (hs : SplitAt S J) (x y : Slice S n k p) (t U : ℝ) :
    (model J n).microK p t U x.val y.val =
      joint normK ((model (sub S J) k.1).microK p t U)
        normK ((model (sub Sᶜ J) k.2).microK p t U) (pieces S x) (pieces S y) := by
  simp only [joint,pieces,form_eq,norm_eq]
  rw [show point x.val.1 y.val.1 = _ from point_cut (base x) (base y),
    show pairs x.val.1 = _ from pairs_split S (base x),
    show hopping J x.val.1 y.val.1 = _ from hopping_cut hs (base x) (base y),
    split_inner S hp,split_energy S hp]
  rw [show Split.restrict S (spin x.val.1) = spin (left S (base x)) from rfl,
    show Split.restrict Sᶜ (spin x.val.1) = spin (right S (base x)) from rfl]
  ring!

end Ohmic.Fock.Hard
