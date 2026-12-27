module

public import Ohmic.HardScale

/-! Deleting links between cells is compression to local occupation sectors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {I : Type} {p t U u : ℝ} {c : V → I}

def keep (c : V → I) (J : V → V → ℝ) (i j : V) := if c i = c j then J i j else 0

def signature (c : V → I) (x : Basis V n) (a : I) := mark {v | c v = a} x

omit [Fintype V] in
theorem keep_graph (hg : Graph J) (c : V → I) : Graph (keep c J) := by
  constructor
  · intro i j
    unfold keep
    split
    · exact hg.bin i j
    exact .inl rfl
  · intro i j
    simp only [keep,hg.sym i j,eq_comm (a:=c i)]
  · intro i
    simp [keep,hg.diag]

omit [Fintype V] in
theorem keep_le (hg : Graph J) (c : V → I) (i j : V) : keep c J i j ≤ J i j := by
  unfold keep
  split
  · exact le_rfl
  exact graph_nn hg i j

omit [Fintype V] in
theorem keep_label {i j : V} (h : keep c J i j ≠ 0) : c i = c j := by
  by_contra hn
  simp [keep,hn] at h

theorem signature_eq {x y : Basis V n} (h : hopping (keep c J) x y ≠ 0) :
    signature c x = signature c y := by
  funext a
  exact preserves (S:={v | c v = a}) (fun i j hij => by
    simp only [mem_ofPred_eq,keep_label hij]) h

theorem drops {x : Basis V n} {s : Bool} {i j : V} (h : live x s i j)
    {S : Set V} (hi : i ∈ S) (hj : j ∉ S) :
    mark S x ≠ mark S (change x s i j) := by
  intro he
  let a : S := ⟨i,hi⟩
  have hl (l : S) : (x.val s l.val).toNat =
      ((change x s i j).val s l.val).toNat + (if l = a then 1 else 0) := by
    by_cases hh : l = a
    · subst l
      simp [a,change,h.1,h.2]
    have hn : l.val ≠ i := fun hh' => hh (Subtype.ext hh')
    have hm : l.val ≠ j := fun hh' => hj (hh' ▸ l.property)
    simp [change,Equiv.swap_apply_of_ne_of_ne hn hm,hh]
  have e := congrFun (congrArg Prod.fst he) s
  simp only [mark,totals,read] at e
  have b := Finset.sum_congr (rfl : (Finset.univ : Finset S) = Finset.univ) (fun l _ => hl l)
  rw [Finset.sum_add_distrib,e] at b
  simp at b

theorem same_hopping {x y : Basis V n} (h : signature c x = signature c y) :
    hopping (keep c J) x y = hopping J x y := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : c i = c j
  · simp [single,factor,keep,hc]
  by_cases hl : live x s i j
  · have he : change x s i j ≠ y := by
      rintro rfl
      exact drops hl (S:={v | c v = c i}) rfl (Ne.symm hc) (congrFun h (c i))
    simp [single,point,he]
  simp [single,factor,hl]

theorem micro_delete [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty (Basis V n)]
    (hg : Graph J) (c : V → I) (p : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ U) :
    (model J n).bottom p t U ≤ (model (keep c J) n).bottom p t U := by
  apply (sharp_micro (graph_reg (keep_graph hg c) n) p ht hu).lower
  apply PSD_pieces (Finset.univ.image (signature (n:=n) c))
    (fun x => signature c x.1) (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro x y h
    have hn : x.1 ≠ y.1 := fun he => h (congrArg (signature c) he)
    have hz : hopping (keep c J) x.1 y.1 = 0 := by by_contra he; exact h (signature_eq he)
    simp [microK,normK,model,hn,hz]
  intro i _
  let f : {x : Full V n p // signature c x.1 = i} → Full V n p := Subtype.val
  convert (sharp_micro (graph_reg hg n) p ht hu).bound.pull f using 1
  funext x y
  have he := same_hopping (J:=J) (x.property.trans y.property.symm)
  simp only [f,form_eq,he]

theorem edge_ge [Nonempty (Basis V n)] {e : ℝ}
    (h : ∀ f : Basis V n → ℝ, e*scalarNorm f ≤ (model J n).effective u f) :
    e ≤ (model J n).effectiveEdge u := by
  have hn : ((model J n).effectiveSet u).Nonempty :=
    ⟨_,fun _ => 1,by simp [scalarNorm,Fintype.card_pos],rfl⟩
  refine le_csInf hn ?_
  rintro _ ⟨a,ha,rfl⟩
  exact (le_div_iff₀ ha).mpr (h a)

/-- The cut leaves the contact penalty unchanged. Reducing a whole configuration
Hamiltonian inside an arithmetic comparison makes kernel replay expensive. -/
theorem cost_model (J : V → V → ℝ) (f : Basis V n → ℝ) :
    (model J n).scalarCost f = ∑ i, pairs i * f i ^ 2 := rfl

theorem cost_keep (c : V → I) (J : V → V → ℝ) (f : Basis V n → ℝ) :
    (model (keep c J) n).scalarCost f = (model J n).scalarCost f :=
  (cost_model _ f).trans (cost_model J f).symm

theorem penalty_model [MeasurableSpace V] (J : V → V → ℝ) (v : Basis V n → Packet V p) :
    (model J n).penalty v = ∑ i, pairs i * br innerK (v i) (v i) := rfl

theorem penalty_keep [MeasurableSpace V] (c : V → I) (J : V → V → ℝ)
    (v : Basis V n → Packet V p) :
    (model (keep c J) n).penalty v = (model J n).penalty v :=
  (penalty_model _ v).trans (penalty_model J v).symm

theorem field_model [MeasurableSpace V] [MeasurableSingletonClass V]
    (J : V → V → ℝ) (v : Basis V n → Packet V p) :
    (model J n).fieldEnergy v = ∑ i, br (energyK (charge (spin i))) (v i) (v i) := rfl

theorem field_keep [MeasurableSpace V] [MeasurableSingletonClass V]
    (c : V → I) (J : V → V → ℝ) (v : Basis V n → Packet V p) :
    (model (keep c J) n).fieldEnergy v = (model J n).fieldEnergy v :=
  (field_model _ v).trans (field_model J v).symm

theorem scalar_delete [Nonempty (Basis V n)] (hg : Graph J) (c : V → I) (hu : 0 ≤ u) :
    (model J n).effectiveEdge u ≤ (model (keep c J) n).effectiveEdge u := by
  have hc := keep_graph hg c
  apply edge_ge
  apply promote (graph_reg hc n)
  intro _ a _ ha _
  have he := effective_le (graph_reg hg n) hu a
  rw [effective] at he ⊢
  rw [cost_keep]
  exact he.trans (sub_le_sub le_rfl (hop_order hg hc (keep_le hg c) ha))

theorem edge_volume [Nonempty (Basis V n)] (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ 4)
    (hu : 0 ≤ u) : -16*(Fintype.card V:ℝ) ≤ (model J n).effectiveEdge u := by
  apply edge_ge
  intro f
  rw [effective]
  linarith only [hop_vol hg hz f,mul_nonneg hu (scalar_nonneg (graph_reg hg n) f)]

theorem edge_particles [Nonempty (Basis V n)] (hg : Graph J) (hz : ∀ i, ∑ j, J i j ≤ 4)
    (hu : 0 ≤ u) : -8*pop n ≤ (model J n).effectiveEdge u := by
  apply edge_ge
  intro f
  rw [effective]
  linarith only [hop_particles hg hz f,mul_nonneg hu (scalar_nonneg (graph_reg hg n) f)]

end Ohmic.Fock.Hard
