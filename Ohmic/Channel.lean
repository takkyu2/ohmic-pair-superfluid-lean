module

public import Ohmic.Kinetic

/-! Separate charge-neutral two-hop sectors from the other channels. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

theorem transition_same {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    transition p d 2 s = G (2*p) d s := by
  rw [transition, G_eq hd hs, q_double,mul_comm p]

theorem transition_other {d s k η : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (hs : 0 ≤ s)
    (hη : 1 ≤ η) (hk : -η ≤ k) (hl : k ≤ 1) :
    |transition p d k s| ≤ η * q p d * G p d s := by
  let x := p * R d s
  have hx : 0 ≤ x := mul_nonneg hp (R_nn hd hs)
  have he : |Real.exp (k*x) - 1| ≤ η * (Real.exp x - 1) := by
    rw [abs_le]
    have h1 := Real.add_one_le_exp (k*x)
    have h2 := Real.add_one_le_exp x
    have h3 := Real.exp_le_exp.mpr (mul_le_of_le_one_left hx hl)
    constructor
    · linarith [mul_le_mul_of_nonneg_right hk hx, mul_le_mul_of_nonneg_left h2
        (by linarith : 0 ≤ η)]
    · linarith [mul_le_mul_of_nonneg_right hη (by linarith : 0 ≤ Real.exp x - 1)]
  rw [transition,G_eq hd hs,abs_mul,abs_of_nonneg (sq_nonneg _),
    show p*k*R d s = k*x by unfold x; ring]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg (q p d))).trans_eq
  unfold x
  ring

def Compatible (T : Net V C) (η : ℝ) : Prop :=
  ∀ i j k, T.B i j ≠ 0 → T.B i k ≠ 0 → T.r j ≠ T.r k →
    -η ≤ link (T.r i) (T.r j) (T.r k) ∧ link (T.r i) (T.r j) (T.r k) ≤ 1

variable [MeasurableSpace V]

def diagonalReturn (T : Net V C) (i : C) (v : C → Packet V p) :=
  ∑ j, ∑ k, T.neutral i j k * br innerK (v j) (v k)

def lossWeight (T : Net V C) (i : C) (v : C → Packet V p) :=
  ∑ j, (∑ k, T.off i j k) * br innerK (v j) (v j)

theorem split_neutral (i : C) (v : C → Packet V p) :
    T.diagonalReturn i v = ∑ a ∈ Finset.univ.image T.r,
      br innerK (∑ j, (if T.r j = a then T.B i j else 0) • v j)
        (∑ k, (if T.r k = a then T.B i k else 0) • v k) := by
  simp only [diagonalReturn,br_sum,br_sum',br_smul,br_smul',Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.image T.r)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (T.r k)]
  · rw [(psd_inner _).swap (v k) (v j)]
    simp only [neutral,block,ite_true]
    split <;> ring
  · intro a _ h
    simp [Ne.symm h]
  · simp

theorem return_nn (i : C) (v : C → Packet V p) : 0 ≤ T.diagonalReturn i v := by
  rw [split_neutral]
  exact Finset.sum_nonneg fun _ _ => (psd_inner _).nn _

theorem loss_nn (h : T.Regular K) (i : C) (v : C → Packet V p) :
    0 ≤ T.lossWeight i v := Finset.sum_nonneg fun j _ =>
  mul_nonneg (Finset.sum_nonneg fun k _ => h.off_nn i j k) ((psd_inner _).nn _)

theorem loss_total (v : C → Packet V p) :
    (∑ i, T.lossWeight i v) = ∑ j, T.other j * br innerK (v j) (v j) :=
  totals T.off (fun j => br innerK (v j) (v j))

variable [MeasurableSingletonClass V] (D : Band (medium V p))

def lowPackets (T : Net V C) (D : Band (medium V p)) (v : C → Packet V p) :=
  fun i => D.rest (charge (T.r i)) (v i)

def P (T : Net V C) (D : Band (medium V p)) (v : C → Packet V p) :=
  fun i => D.proj (charge (T.r i)) (v i)

def Q (T : Net V C) (D : Band (medium V p)) (v : C → Packet V p) :=
  fun i => D.excited (charge (T.r i)) (v i)

variable {η : ℝ}

theorem two_step (hp : 0 ≤ p) (h : T.Regular K) (hη : 1 ≤ η) (hc : T.Compatible η)
    (v : C → Packet V p) (i j k : C) {s : ℝ} (hs : 0 ≤ s) :
    T.B i j * T.B i k * br (D.qK (charge (T.r i)) s) (T.P D v j) (T.P D v k) ≤
    G (2*p) D.d s * (T.neutral i j k *
      br innerK (T.lowPackets D v j) (T.lowPackets D v k)) +
    (η * q p D.d * G p D.d s) * (T.off i j k *
      ((br innerK (T.lowPackets D v j) (T.lowPackets D v j) +
        br innerK (T.lowPackets D v k) (T.lowPackets D v k))/2)) := by
  by_cases hj : T.B i j = 0
  · simp [neutral,off,hj]
  by_cases hk : T.B i k = 0
  · simp [neutral,off,hk]
  have h1 := h.edge i j hj
  have h2 := h.edge i k hk
  unfold P lowPackets
  rw [D.proj_q hp hs _ _ _ h1 h2]
  unfold neutral off block
  by_cases hr : T.r j = T.r k
  · rw [ite_eq_left hr,hr,h2,transition_same D.pos hs]
    exact le_of_eq (by ring)
  rw [ite_eq_right hr]
  obtain ⟨ho,ho'⟩ := hc i j k hj hk hr
  have he := transition_other hp D.pos hs hη ho ho'
  let u := D.rest (charge (T.r j)) (v j)
  let w := D.rest (charge (T.r k)) (v k)
  have hu : |br innerK u w| ≤ (br innerK u u + br innerK w w)/2 := by
    rw [abs_le]
    have ha := (psd_inner _).nn (u+w)
    rw [br_add,br_add',br_add',(psd_inner _).swap w u] at ha
    constructor <;> linarith [(psd_inner _).twice u w]
  have hl := mul_le_mul he hu (abs_nonneg _) ((abs_nonneg _).trans he)
  rw [← abs_mul] at hl
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl)
    (mul_nonneg (h.nn i j) (h.nn i k))).trans_eq
  unfold u w
  ring

end Net

end Fock
end Ohmic
