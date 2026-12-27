module

public import Ohmic.SpinKinetic
public import Ohmic.Lattice

/-! The same real hopping matrix in the two species, with opposite sources. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic.Fock.Spin

open Classical Net

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω}
  {J : V → V → ℝ} {t u v z : ℝ}

def solo (r : V → Source Ω) (J : V → V → ℝ) : Spin Ω V := ⟨r,J,fun _ => 0⟩
def twin (r : V → Source Ω) (J : V → V → ℝ) : Spin Ω (V × V) where
  r i := ⟨fun x => r i.1 x - r i.2 x,(r i.1).bm.sub (r i.2).bm⟩
  B := (pairNet J).B
  D i := point i.1 i.2
def pairBinding (b : Reservoir Ω) (r : V → Source Ω) (J : V → V → ℝ) (t u : ℝ) :=
  2*(solo r J).bottom b t 0 - (twin r J).bottom b t u

omit [Fintype V] in
theorem point_nn (i j : V) : 0 ≤ point i j := by unfold point; split <;> norm_num

variable (r : V → Source Ω)

theorem solo_control (hs : ∀ i j, J i j = J j i) : (solo r J).Control (scale J) :=
  ⟨hs,row_scale _,fun _ => le_rfl⟩

theorem twin_control (hs : ∀ i j, J i j = J j i) :
    (twin r J).Control (scale (pairNet J).B) := by
  apply control _ _ (fun _ => point_nn ..)
  intro i j
  simp only [twin,pairNet,hs i.1 j.1,hs i.2 j.2,eq_comm (a:=i.1),eq_comm (a:=i.2)]

omit [Fintype V] in
theorem twin_nn (h : ∀ i j, 0 ≤ J i j) (i j : V × V) : 0 ≤ (twin r J).B i j := by
  simp only [twin,pairNet]
  exact add_nonneg (by split; exact h ..; exact le_rfl) (by split; exact h ..; exact le_rfl)

theorem slope [Nonempty V] (hs : ∀ i j, J i j = J j i) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : u ≤ v) :
    pairBinding b r J t u - (v-u) ≤ pairBinding b r J t v ∧
      pairBinding b r J t v ≤ pairBinding b r J t u := by
  have hr := twin_control r hs
  have hh : (twin r J).bottom b t v - (v-u) ≤ (twin r J).bottom b t u := by
    apply bottom_ge
    intro w
    have he := hr.estimate ht (hu.trans hv) w
    have hm : (twin r J).penalty w ≤ size w := Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left ((psd_inner _).nn _) (by change point i.1 i.2 ≤ 1; unfold point; split <;> norm_num)
    rw [energy] at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hv)]
  have hg : (twin r J).bottom b t u ≤ (twin r J).bottom b t v := by
    apply bottom_ge
    intro w
    have he := hr.estimate ht hu w
    rw [energy] at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_right hv (hr.penalty_nn w)]
  unfold pairBinding
  constructor <;> linarith

end Ohmic.Fock.Spin
