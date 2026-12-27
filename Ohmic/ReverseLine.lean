module

public import Ohmic.Common

/-! Exact jump weights under time reversal, including the pre/post-jump occupations. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Reverse

open Classical

variable {V : Type} {M : ℕ}

abbrev rev (x : Line V M) : Line V M :=
  (⟨x.1.n,x.1.start,fun i => (x.1.edge i).swap⟩,
    fun n => if n < x.1.n then 1-x.2 n else x.2 n)

theorem inv : Function.Involutive (rev (V := V) (M := M)) := by
  rintro ⟨⟨n,m,b⟩,s⟩
  simp only [rev,Prod.swap_swap,Prod.mk.injEq]
  simp
  funext i
  split <;> ring

theorem at_jump (x : Line V M) (i : Fin x.1.n) : time (rev x) i = 1-time x i := by
  simp [time,rev,i.isLt]

variable {x y : Line V M}

theorem jump_zero (hx : legal x) (j : V) : ∑ i, jump (x.1.edge i) j = 0 := by
  have h := hx.2.2.1 j
  simpa only [raw,fun i => (hx.1 i).1.2,ite_true,add_eq_left] using h

theorem before (hx : legal x) (s : ℝ) (j : V) :
    raw (rev x) (1-s) j = raw x s j +
      ∑ i, if time x i = s then jump (x.1.edge i) j else 0 := by
  rw [raw,raw]
  have hh (i : Fin x.1.n) :
      (if time (rev x) i < 1-s then jump ((rev x).1.edge i) j else 0) =
      ((if time x i < s then jump (x.1.edge i) j else 0) +
       (if time x i = s then jump (x.1.edge i) j else 0)) - jump (x.1.edge i) j := by
    simp only [at_jump,sub_lt_sub_iff_left]
    rcases lt_trichotomy (time x i) s with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    simp only [h,h.not_gt,h.ne',ite_true,ite_false,jump,Prod.fst_swap,Prod.snd_swap]
    ring
  simp only [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib,jump_zero hx,sub_zero,add_assoc]

theorem after (hx : legal x) (i : Fin x.1.n) (j : V) :
    raw (rev x) (time (rev x) i) j = raw x (time x i) j + jump (x.1.edge i) j := by
  rw [at_jump,before hx]
  simp [hx.2.1.eq_iff]

theorem legal_rev (hx : legal x) : legal (rev x) := by
  refine ⟨fun i => ⟨?_,(hx.1 i).2.symm⟩,?_,fun j => ?_,fun i j => ?_⟩
  · rw [at_jump]
    exact ⟨sub_pos.mpr (hx.1 i).1.2,sub_lt_self _ (hx.1 i).1.1⟩
  · intro i k h
    rw [at_jump,at_jump] at h
    exact hx.2.1 (sub_right_inj.mp h)
  · have h := before hx 0 j
    have h0 (i) : 0 < time x i := (hx.1 i).1.1
    simpa [raw,fun i => (h0 i).ne',fun i => (h0 i).not_gt,rev] using h
  obtain ⟨z,hz⟩ := post hx i
  rw [after hx,← hz]
  exact raw_bounds hx _ _

theorem legal_iff : legal (rev x) ↔ legal x :=
  ⟨fun h => inv x ▸ legal_rev h,legal_rev⟩

theorem jump_factor (hx : legal x) (i : Fin x.1.n) : boson (rev x) i = boson x i := by
  rw [boson,boson,occ_eq_raw (legal_rev hx),occ_eq_raw (legal_rev hx),occ_eq_raw hx,
    occ_eq_raw hx,after hx,after hx]
  congr 1
  simp only [jump,Prod.fst_swap,Prod.snd_swap,(hx.1 i).2,(hx.1 i).2.symm,ite_true,ite_false]
  push_cast
  ring

theorem at_reg (hx : legal x) {s : ℝ} (hs : ∀ i, time x i ≠ s) :
    state (rev x) (1-s) = state x s := by
  funext j
  apply Fin.ext
  simp [state,before hx,hs]

theorem state_ae (hx : legal x) : ∀ᵐ s ∂unitTime, state (rev x) (1-s) = state x s := by
  have ht : ∀ᵐ s ∂unitTime, ∀ i, time x i ≠ s := by
    rw [ae_all_iff]
    intro i
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp [eq_comm (a := time x i)]
  exact ht.mono fun _ => at_reg hx

theorem wind (a : V × V → ℤ) (ha : ∀ e, a e.swap = -a e) (x : Line V M) :
    winding a (rev x) = -winding a x := by
  simp [winding,rev,ha,Finset.sum_neg_distrib]

variable [Fintype V]

theorem rev_meas : Measurable (rev (V := V) (M := M)) := by
  let g : Word V M → Word V M := fun w => ⟨w.n,w.start,fun i => (w.edge i).swap⟩
  refine ((measurable_of_countable g).comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  refine Measurable.ite (measurableSet_lt measurable_const
    ((measurable_of_countable (fun w : Word V M => w.n)).comp measurable_fst))
    (measurable_const.sub ((measurable_pi_apply i).comp measurable_snd))
    ((measurable_pi_apply i).comp measurable_snd)

theorem time_preserved : MeasurePreserving (fun s : ℝ => 1-s) unitTime unitTime := by
  have hm : MeasurePreserving (fun s : ℝ => 1-s) volume volume :=
    volume.measurePreserving_sub_left 1
  have he : (fun s : ℝ => 1-s) ⁻¹' Ioo 0 1 = Ioo (0:ℝ) 1 := by
    ext s; simp only [Set.mem_preimage,Set.mem_Ioo]; constructor <;> intro h <;>
      constructor <;> linarith
  unfold unitTime
  simpa only [he] using hm.restrict_preimage (measurableSet_Ioo (a:=0) (b:=1))

def mirror : ℝ ≃ᵐ ℝ :=
  ⟨⟨fun s => 1-s,fun s => 1-s,fun _ => sub_sub_cancel ..,fun _ => sub_sub_cancel ..⟩,
    time_preserved.measurable,time_preserved.measurable⟩

end Ohmic.Reverse
