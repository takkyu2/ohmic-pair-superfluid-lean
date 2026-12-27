module

public import Ohmic.Integer

/-! Variational edges and tensor sums of arbitrary form cores. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Split

open Classical

variable {X Y Z : Type}

/-- A sharp lower bound on all finite superpositions. The metric can have a radical. -/
structure Sharp (N H : Ker X) (e : ℝ) : Prop where
  norm : PSD N
  bound : PSD (fun x y => H x y - e * N x y)
  test : ∀ a : ℝ, e < a → ∃ v, 0 < br N v v ∧ br H v v < a * br N v v

def times (N : Ker X) (M : Ker Y) : Ker (X × Y) := fun x y => N x.1 y.1 * M x.2 y.2

def joint (N H : Ker X) (M G : Ker Y) : Ker (X × Y) :=
  fun x y => H x.1 y.1 * M x.2 y.2 + N x.1 y.1 * G x.2 y.2

def tensor (v : Vec X) (w : Vec Y) : Vec (X × Y) :=
  ∑ x ∈ v.support, ∑ y ∈ w.support, (v x * w y) • ket (x,y)

theorem br_tensor (N : Ker X) (M : Ker Y) (v : Vec X) (w : Vec Y) :
    br (times N M) (tensor v w) (tensor v w) = br N v v * br M w w := by
  simp only [tensor,br_sum,br_smul]
  simp only [br_sum',br_smul',br_kk,times,Finset.mul_sum]
  rw [br_expand N,br_expand M,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

variable {N H : Ker X} {M G : Ker Y} {e f : ℝ}

theorem Sharp.prod (h : Sharp N H e) (g : Sharp M G f) :
    Sharp (times N M) (joint N H M G) (e+f) := by
  refine ⟨(h.norm.pull Prod.fst).mul (g.norm.pull Prod.snd),?_,?_⟩
  · have he := ((h.bound.pull (@Prod.fst X Y)).mul (g.norm.pull Prod.snd)).add
      ((h.norm.pull Prod.fst).mul (g.bound.pull Prod.snd))
    convert he using 1
    funext x y
    unfold joint times
    ring
  intro a ha
  obtain ⟨v,hv,hv'⟩ := h.test (e+(a-e-f)/2) (by linarith)
  obtain ⟨w,hw,hw'⟩ := g.test (f+(a-e-f)/2) (by linarith)
  refine ⟨tensor v w,by rw [br_tensor]; exact mul_pos hv hw,?_⟩
  change br (fun x y => times H M x y + times N G x y) _ _ < _
  rw [br_plus,br_tensor,br_tensor,br_tensor]
  linarith only [mul_lt_mul_of_pos_right hv' hw,mul_lt_mul_of_pos_left hw' hv]

theorem Sharp.lower (h : Sharp N H e) {a : ℝ}
    (ha : PSD (fun x y => H x y - a * N x y)) : a ≤ e := by
  by_contra! hx
  obtain ⟨v,-,hv⟩ := h.test a hx
  have h' := ha.nn v
  rw [br_minus,br_mul] at h'
  linarith

theorem Sharp.relax (h : Sharp N H e) {a : ℝ} (ha : a ≤ e) :
    PSD (fun x y => H x y - a * N x y) := by
  convert h.bound.add (h.norm.scale (sub_nonneg.mpr ha)) using 1
  funext x y
  ring

theorem Sharp.surj (h : Sharp N H e) {r : Z → X} (hr : Function.Surjective r) :
    Sharp (fun x y => N (r x) (r y)) (fun x y => H (r x) (r y)) e := by
  refine ⟨h.norm.pull r,h.bound.pull r,fun a ha => ?_⟩
  obtain ⟨v,hv,hv'⟩ := h.test a ha
  choose s hs using hr
  refine ⟨send s (fun _ => 1) v,?_⟩
  simpa only [br_send,br_send',hs,one_mul] using And.intro hv hv'

theorem PSD_sum {ι : Type} (s : Finset ι) (K : ι → Ker X)
    (hp : ∀ i ∈ s, PSD (K i)) : PSD (fun x y => ∑ i ∈ s, K i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using PSD.zero (X := X)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i (by simp)).add (ih fun j hj => hp j (by simp [hj]))

theorem PSD_pieces {ι : Type} (s : Finset ι) (r : X → ι) (hr : ∀ x, r x ∈ s)
    (h0 : ∀ x y, r x ≠ r y → H x y = 0)
    (h : ∀ i ∈ s, PSD (fun x y : {x // r x = i} => H x.val y.val)) :
    PSD H := by
  let K : ι → Ker X := fun i x y => if r x = i then (if r y = i then H x y else 0) else 0
  have he : H = fun x y => ∑ i ∈ s, K i x y := by
    funext x y
    rw [Finset.sum_eq_single (r x)]
    · by_cases hj : r x = r y
      · simp [K,hj]
      · simp [K,h0 x y hj]
    · intro j _ hj
      simp [K,hj.symm]
    · exact fun hn => (hn (hr x)).elim
  rw [he]
  apply PSD_sum s K
  intro i hi
  by_cases hx : ∃ x, r x = i
  · obtain ⟨x,hx⟩ := hx
    let f : X → {x // r x = i} := fun y => if hy : r y = i then ⟨y,hy⟩ else ⟨x,hx⟩
    have hh := ((h i hi).pull f).mul
      (PSD.rank (fun y => if r y = i then (1:ℝ) else 0))
    convert hh using 1
    funext u v
    by_cases hu : r u = i <;> by_cases hv : r v = i <;> simp [K,hu,hv,f]
  push Not at hx
  simpa [K,hx] using PSD.zero (X := X)

end Ohmic.Fock.Split
