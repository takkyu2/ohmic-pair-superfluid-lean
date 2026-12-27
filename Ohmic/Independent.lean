module

public import Ohmic.Contract

/-! Independence, exact factorization and the local expansion for a normalized complex clock law. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Tensor

variable {E V Ω : Type} [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype Ω]
  {R : Type} [CommSemiring R]

def weight (p : E → Ω → R) (y : E → Ω) := ∏ e, p e (y e)

def eval (p : E → Ω → R) (f : (E → Ω) → R) :=
  ∑ y, weight p y * f y

def Normal (p : E → Ω → R) := ∀ e, ∑ y, p e y = 1

variable {p : E → Ω → R} {f g : (E → Ω) → R} {s t : Finset E}

theorem weight_sum (p : E → Ω → R) :
    ∑ y, weight p y = ∏ e, ∑ z, p e z := by
  exact (Fintype.prod_sum p).symm

theorem Normal.sum (hp : Normal p) : ∑ y, weight p y = 1 := by
  rw [weight_sum]
  exact prod_eq_one fun i _ => hp i

theorem eval_const (hp : Normal p) (c : R) : eval p (fun _ => c) = c := by
  rw [eval,← sum_mul,hp.sum,one_mul]

omit [Fintype Ω] in
theorem weight_swap (p : E → Ω → R) (s : Finset E) (x y : E → Ω) :
    weight p (mix s x y) * weight p (mix s y x) = weight p x * weight p y := by
  simp only [weight,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [mix,h,mul_comm]

theorem independent (hp : Normal p) (hf : Uses s f) (hg : Uses t g) (hd : Disjoint s t) :
    eval p (fun x => f x * g x) = eval p f * eval p g := by
  have h := (swap t).sum_comp (fun z : (E → Ω) × (E → Ω) =>
    weight p z.1 * weight p z.2 * (f z.1 * g z.1))
  simp only [swap,Equiv.coe_fn_mk,Fintype.sum_prod_type,weight_swap,hf.left hd,
    hg.right (Subset.refl t)] at h
  have he (x y : E → Ω) :
      weight p x * weight p y * (f x * g x) = weight p x * (f x * g x) * weight p y := by ring
  have he' (x y : E → Ω) :
      weight p x * weight p y * (f x * g y) = weight p x * f x * (weight p y * g y) := by ring
  simp only [he',he,← mul_sum,hp.sum,mul_one,← sum_mul] at h
  exact h.symm

omit [DecidableEq V] [Fintype E] [Fintype Ω] in
theorem Uses.prod {B : Type} [CommMonoid B] {r : V → Finset E}
    {u : Finset V} {F : V → (E → Ω) → B} (hf : ∀ i ∈ u, Uses (r i) (F i)) :
    Uses (u.biUnion r) (fun x => ∏ i ∈ u, F i x) :=
  fun x y he => prod_congr rfl fun i hi => hf i hi x y
    (fun e he' => he e (mem_biUnion.mpr ⟨i,hi,he'⟩))

def near (H : E → Finset V) (v : V) :=
  ((Thin.incident H v).biUnion H).erase v

theorem readers_disjoint {H : E → Finset V} {u v : Finset V}
    (hd : Disjoint u v) (he : Disjoint (LocalSum.rim (near H) u) v) :
    Disjoint (u.biUnion (Thin.incident H)) (v.biUnion (Thin.incident H)) := by
  apply disjoint_left.mpr
  intro e hu hv
  obtain ⟨i,hi,h₁⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,h₂⟩ := mem_biUnion.mp hv
  have hne : j ≠ i := fun h => disjoint_left.mp hd (h ▸ hi) hj
  exact disjoint_left.mp he (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr
    ⟨hne,mem_biUnion.mpr ⟨e,h₁,(mem_filter.mp h₂).2⟩⟩⟩) hj

def moment (p : E → Ω → R) (F : V → (E → Ω) → R) (u : Finset V) :=
  eval p fun x => ∏ i ∈ u, F i x

theorem factor {H : E → Finset V} {F : V → (E → Ω) → R} (hp : Normal p)
    (hf : ∀ v, Uses (Thin.incident H v) (F v)) {u v : Finset V}
    (hd : Disjoint u v) (he : Disjoint (LocalSum.rim (near H) u) v) :
    moment p F (u ∪ v) = moment p F u * moment p F v := by
  simp only [moment,prod_union hd]
  exact independent hp (Uses.prod fun i _ => hf i) (Uses.prod fun i _ => hf i)
    (readers_disjoint hd he)

theorem expand {p : E → Ω → ℂ} (F : V → (E → Ω) → ℂ) (u : Finset V) :
    LocalSum.z (moment p (fun i x => F i x - 1)) u =
      eval p fun x => ∏ i ∈ u, F i x := by
  rw [LocalSum.z_eq]
  simp only [moment,eval]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  simpa using (prod_add (fun i => F i x - 1) (fun _ => (1:ℂ)) u).symm

end Tensor

end Phase
end Ohmic
