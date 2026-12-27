module

public import Ohmic.HardMatching

/-! Decomposing the directed torus edges into eight matchings via parity and direction. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {L : ℕ} [NeZero L] {d : Square L} {M : ℝ}

def shade (he : Even L) (x : Square L) : ZMod 2 :=
  let π := ZMod.castHom (even_iff_two_dvd.mp he) (ZMod 2)
  π x.1 + π x.2

omit [NeZero L] in
theorem shade_add (he : Even L) (x y : Square L) :
    shade he (x+y) = shade he x + shade he y := by
  simp only [shade,Prod.fst_add,Prod.snd_add,map_add]
  abel

omit [NeZero L] in
theorem shade_step (he : Even L) (hd : d ∈ steps L) (x : Square L) :
    shade he (x+d) ≠ shade he x := by
  rw [shade_add]
  simp only [steps,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;>
    simp only [shade,map_one,map_neg,map_zero,zero_add,add_zero] <;> simp

def classes (he : Even L) (d : Square L) (b : ZMod 2) :=
  (Finset.univ.filter (fun x => shade he x = b)).image (fun x => (x,x+d))

theorem matching_classes (he : Even L) (hd : d ∈ steps L) (b : ZMod 2) :
    Matching (square L) (classes he d b) := by
  constructor
  · intro e h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    simp [square,hd]
  intro e h f g hn
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp g
  have hc := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have ht : y ≠ x := by rintro rfl; exact hn rfl
  exact ⟨ht,fun ha => shade_step he hd x ((congrArg (shade he) ha.symm).trans hc.symm),
    fun ha => shade_step he hd y ((congrArg (shade he) ha).trans hc),
    fun ha => ht (add_right_cancel ha)⟩

theorem sum_by_steps (B : Square L → Square L → ℝ) :
    weightedEdges (square L) B = ∑ d ∈ steps L, ∑ i, B i (i+d) := by
  rw [Finset.sum_comm (s:=steps L)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => square L x y * B x y)]
  simp [square,ite_mul]

theorem class_total (he : Even L) (d : Square L) (S : Set (Square L))
    (f : Basis (Square L) n → ℝ) :
    (∑ b, bonus S (classes he d b) f) = ∑ x, benefit S f x (x+d) := by
  have h (b : ZMod 2) : bonus S (classes he d b) f =
      ∑ x : Square L, if shade he x = b then benefit S f x (x+d) else 0 := by
    unfold bonus classes
    rw [Finset.sum_image (by intro i _ j _ hij; exact congrArg Prod.fst hij)]
    rw [Finset.sum_filter]
  simp only [h]
  rw [Finset.sum_comm]
  simp

theorem averaged (hL : 4 ≤ L) (he : Even L) (S : Set (Square L))
    (hb : ∀ f : Basis (Square L) n → ℝ, Pure f → score (square L) f ≤ M * scalarNorm f)
    (f : Basis (Square L) n → ℝ) (hf : Pure f) (hs : ∀ i ∈ S, Fixed f i) :
    8*score (square L) f + weightedEdges (square L) (benefit S f) ≤ 8*M * scalarNorm f := by
  have h3 : 3 ≤ L := by omega
  have hh (d) (hd : d ∈ steps L) (b : ZMod 2) :
      score (square L) f + bonus S (classes he d b) f ≤ M * scalarNorm f :=
    matching_bound (square_regular h3) hb (matching_classes he hd b) S f hf
      (fun e _ => ⟨hs e.1,hs e.2⟩)
  have hm := Finset.sum_le_sum (s:=steps L)
    (fun d hd => Finset.sum_le_sum (s:=Finset.univ) (fun b _ => hh d hd b))
  simp only [Finset.sum_add_distrib,class_total,Finset.sum_const,Finset.card_univ,ZMod.card,
    steps_card h3,nsmul_eq_mul,Nat.cast_ofNat] at hm
  rw [sum_by_steps]
  linarith only [hm]

end Ohmic.Fock.Hard
