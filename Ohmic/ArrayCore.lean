module

public import Ohmic.Sharp

/-! From array Rayleigh quotients to kernels on matter times reservoir labels. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Split

open Classical

variable {C X Y : Type} [Fintype C]

theorem from_quotients {Y : Type} (π : Y → Vec X) (surj : Function.Surjective π)
    (N H : Ker X) (n h : Y → ℝ) (a : ℝ)
    (en : ∀ v, br N (π v) (π v) = n v) (eh : ∀ v, br H (π v) (π v) = h v)
    (ns : ∀ x y, N x y = N y x) (hs : ∀ x y, H x y = H y x)
    (hn : ∀ v, 0 ≤ n v) (low : ∀ v, a*n v ≤ h v)
    (edge : a = sInf {r | ∃ v, 0 < n v ∧ h v / n v = r})
    (inh : ∃ v, 0 < n v) : Sharp N H a := by
  refine ⟨⟨ns,fun w => ?_⟩,⟨fun x y => by rw [hs x y,ns x y],fun w => ?_⟩,?_⟩
  · obtain ⟨v,rfl⟩ := surj w
    rw [en]
    exact hn v
  · obtain ⟨v,rfl⟩ := surj w
    rw [br_minus,br_mul,en,eh]
    exact sub_nonneg.mpr (low v)
  intro b hb
  rw [edge] at hb
  obtain ⟨v,hv⟩ := inh
  by_contra! h'
  exact hb.not_ge (le_csInf ⟨_,v,hv,rfl⟩ (by
    rintro _ ⟨u,hu,rfl⟩
    rw [le_div_iff₀ hu,← eh,← en]
    exact h' _ ((en u).symm ▸ hu)))

def pack (v : C → Vec X) : Vec (C × X) :=
  ∑ i, send (Prod.mk i) (fun _ => 1) (v i)

theorem pack_surj : Function.Surjective (pack (C := C) (X := X)) := by
  intro w
  induction w using packet_induction with
  | zero => exact ⟨fun _ => 0,by simp [pack]⟩
  | add u v hu hv =>
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact ⟨a+b,by simp [pack,Finset.sum_add_distrib]⟩
  | atom c x =>
    rcases x with ⟨i,f⟩
    refine ⟨fun j => if j=i then c • ket f else 0,?_⟩
    unfold pack
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

theorem br_pack (K : Ker (C × X)) (v w : C → Vec X) :
    br K (pack v) (pack w) =
      ∑ i, ∑ j, br (fun f g => K (i,f) (j,g)) (v i) (w j) := by
  simp only [pack,br_sum]
  simp only [br_sum',br_send,br_send',one_mul]

theorem br_full (K : Ker C) (v : Vec C) :
    br K v v = ∑ i, ∑ j, K i j * (v i * v j) := by
  rw [br_expand]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ v.support)
    (f := fun i => ∑ j, K i j * (v i * v j)) (by
      intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ v.support)
    (f := fun j => K i j * (v i * v j)) (by
      intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj])]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ohmic.Fock.Split
