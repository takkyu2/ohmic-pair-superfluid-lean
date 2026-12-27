module

public import Ohmic.SpinPair

/-! Shift the matter energy by a scalar before taking a transfer bound. The binding energy is unchanged. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Spin

open Classical Net

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}
    {T : Spin Ω C} {K t U : ℝ}

def adjust (J : C → C → ℝ) (t c : ℝ) (i j : C) := t * J i j + c * point i j

omit [Fintype C] in
theorem sym_adjust {J : C → C → ℝ} (h : ∀ i j, J i j = J j i) (t c : ℝ)
    (i j : C) : adjust J t c i j = adjust J t c j i := by
  simp only [adjust,h i j,point,eq_comm (a:=i)]

def rebase (T : Spin Ω C) (t c : ℝ) := { T with B := adjust T.B t c }

theorem rebase_energy (t c U : ℝ) (v : Family C b) :
    (T.rebase t c).energy 1 U v = T.energy t U v - c * size v := by
  have he : (T.rebase t c).kinetic v v = t*T.kinetic v v + c*size v := by
    simp only [kinetic,size,rebase,adjust,add_mul,Finset.sum_add_distrib,
      Finset.mul_sum,mul_assoc]
    simp [point,ite_mul]
  rw [energy,he,energy]
  change T.fieldEnergy v + U*T.penalty v - _ = _
  ring

theorem rebase_edge [Nonempty C] (b : Reservoir Ω) (h : T.Control K) (ht : 0 ≤ t)
    (hu : 0 ≤ U) (c : ℝ) :
    (T.rebase t c).bottom b 1 U = T.bottom b t U - c := by
  have hc := (T.rebase t c).control (sym_adjust h.sym t c) h.cost
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    apply bottom_ge
    intro v
    have hh := hc.estimate zero_le_one hu v
    rw [rebase_energy] at hh
    linarith only [hh]
  apply bottom_ge
  intro v
  rw [rebase_energy]
  linarith only [h.estimate ht hu v]

variable {V : Type} [Fintype V] (r : V → Source Ω) {J : V → V → ℝ}

omit [Fintype V] in
theorem twin_adjust (J : V → V → ℝ) (t c : ℝ) :
    twin r (adjust J t c) = (twin r J).rebase t (2*c) := by
  have h : (pairNet (adjust J t c)).B = adjust (pairNet J).B t (2*c) := by
    funext i j
    simp only [pairNet,adjust,point,Prod.ext_iff]
    by_cases hx : i.1 = j.1 <;> by_cases hy : i.2 = j.2 <;>
      simp only [hx,hy,ite_true,ite_false,true_and,false_and,and_false] <;> ring
  simp only [twin,rebase,h]

variable [Nonempty V]

theorem pair_adjust (b : Reservoir Ω) (h : ∀ i j, J i j = J j i) (ht : 0 ≤ t)
    (hu : 0 ≤ U) (c : ℝ) :
    pairBinding b r (adjust J t c) 1 U = pairBinding b r J t U := by
  rw [pairBinding,pairBinding,twin_adjust,show solo r (adjust J t c) = (solo r J).rebase t c from rfl,
    rebase_edge b (solo_control r h) ht le_rfl, rebase_edge b (twin_control r h) ht hu]
  ring

end Ohmic.Fock.Spin
